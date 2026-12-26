"""Phase 4 (v3.0) reconnaissance script for OEIS A160324.

Executed on Google Colab (colab-mcp) to produce certificates/colab_phase4_sqdiv_recon.json:
  - Probe 1: m = 3 orthogonal sphere bijection (s^2 + t^2 + u^2 = 2(6n + 1)) across
             0 <= n <= 100,000, plus minimal Euler/Hurwitz 3x3 similarity rotation
             covers (R^T R = d^2 I_3) for d = 49 (0-split Weyl chamber) and d = 35
             (2-way split Weyl chamber), empirically tested on k in [0..10,000].
  - Probe 2: m >= 4 remainder-window forced square divisors (exists_remainder_dvd_sq)
             across m in [12..100] and odd d in {3, 5, 7} with gcd(d, (m-1)m(m+1)) = 1
             and m >= d^2 + 2.
  - Probe 3: Polygonal buffer-squaring engine for OeisA160324.conjecture2:
             exact Lean Canonical overlap failure threshold max_fail_Q(t) for t in [1..8],
             quintic tower bounds (U_1, U_2, U_3) for m in [12..200], and general
             conjecture2_degree_tower invariants for t in [1..4].
"""

from __future__ import annotations

import itertools
import json
import math
import time
from typing import Any, Dict, List, Set, Tuple


def tri(n: int) -> int:
    """Triangular number matching Lean 4: n * (n - 1) / 2."""
    return n * (n - 1) // 2


def poly(k: int, x: int) -> int:
    """Polygonal number matching Lean 4: (k - 2) * (x * (x - 1) / 2) + x."""
    return (k - 2) * tri(x) + x


def sphere_forward(x: int, y: int, z: int) -> Tuple[int, int, int]:
    return (
        2 * x + 3 * y + 2 * z - 1,
        2 * x - 3 * y + 2 * z,
        2 * x - 4 * z + 1,
    )


def sphere_inverse(s: int, t: int, u: int) -> Tuple[int, int, int]:
    assert (s - t + 1) % 6 == 0 and s - t + 1 >= 0
    assert (s + t - 2 * u + 3) % 12 == 0 and s + t - 2 * u + 3 >= 0
    assert (s + t + u) % 6 == 0 and s + t + u >= 0
    x = (s + t + u) // 6
    y = (s - t + 1) // 6
    z = (s + t - 2 * u + 3) // 12
    return (x, y, z)


def mat_mul_vec(R: Tuple[Tuple[int, ...], ...], v: Tuple[int, int, int]) -> Tuple[int, int, int]:
    return (
        R[0][0] * v[0] + R[0][1] * v[1] + R[0][2] * v[2],
        R[1][0] * v[0] + R[1][1] * v[1] + R[1][2] * v[2],
        R[2][0] * v[0] + R[2][1] * v[1] + R[2][2] * v[2],
    )


def is_orth_sim(R: Tuple[Tuple[int, ...], ...], d: int) -> bool:
    d2 = d * d
    for j in range(3):
        for k in range(3):
            dot = sum(R[i][j] * R[i][k] for i in range(3))
            if dot != (d2 if j == k else 0):
                return False
    return True


def maps_rays_to_octant(R: Tuple[Tuple[int, ...], ...], rays: List[Tuple[int, int, int]]) -> bool:
    for r in rays:
        s, t, u = mat_mul_vec(R, r)
        if not (s - t >= 0 and s + t - 2 * u >= 0 and s + t + u >= 0):
            return False
    return True


def hits_congruence(R: Tuple[Tuple[int, ...], ...], v: Tuple[int, int, int]) -> bool:
    s, t, u = mat_mul_vec(R, v)
    return ((s - t + 1) % 6 == 0) and ((s + t - 2 * u + 3) % 12 == 0) and ((s + t + u) % 6 == 0)


def euler_mats_for_d(d: int) -> List[Tuple[Tuple[int, ...], ...]]:
    lim = math.isqrt(d)
    quats = []
    for a in range(0, lim + 1):
        for b in range(-lim, lim + 1):
            if a * a + b * b > d:
                continue
            for c in range(-lim, lim + 1):
                if a * a + b * b + c * c > d:
                    continue
                rem = d - (a * a + b * b + c * c)
                e = math.isqrt(rem)
                if e * e == rem:
                    quats.append((a, b, c, e))
                    if e > 0:
                        quats.append((a, b, c, -e))
    mats = set()
    for a, b, c, e in quats:
        M = (
            (a * a + b * b - c * c - e * e, 2 * (b * c - a * e), 2 * (b * e + a * c)),
            (2 * (b * c + a * e), a * a - b * b + c * c - e * e, 2 * (c * e - a * b)),
            (2 * (b * e - a * c), 2 * (c * e + a * b), a * a - b * b - c * c + e * e),
        )
        for perm in itertools.permutations(range(3)):
            for sg in itertools.product((-1, 1), repeat=3):
                R = tuple(tuple(sg[i] * M[perm[i]][j] for j in range(3)) for i in range(3))
                mats.add(R)
    return sorted(mats)


def greedy_cover(
    good: List[Tuple[Tuple[int, ...], ...]],
    all_res: List[Tuple[int, int, int]],
) -> Tuple[List[List[List[int]]], int]:
    cov_map = [(R, {v for v in all_res if hits_congruence(R, v)}) for R in good]
    uncov: Set[Tuple[int, int, int]] = set(all_res)
    chosen = []
    while uncov:
        best_R, best_set = max(cov_map, key=lambda x: len(x[1] & uncov))
        gain = len(best_set & uncov)
        if gain == 0:
            break
        chosen.append([list(row) for row in best_R])
        uncov -= best_set
    return chosen, len(all_res) - len(uncov)


def sum_three_squares_fast(target: int) -> Tuple[int, int, int]:
    """Find s >= t >= u >= 0 with s^2 + t^2 + u^2 = target (for 2*odd)."""
    r1 = math.isqrt(target)
    for s in range(r1, -1, -1):
        rem1 = target - s * s
        if 3 * s * s < target:
            break
        r2 = min(s, math.isqrt(rem1))
        for t in range(r2, -1, -1):
            rem2 = rem1 - t * t
            if rem2 > t * t:
                break
            u = math.isqrt(rem2)
            if u * u == rem2:
                return (s, t, u)
    raise AssertionError(f"No 3-square representation found for {target}")


def run_probe_1() -> Dict[str, Any]:
    t_start = time.perf_counter()
    # 1a. Verify m=3 orthogonal sphere bijection across 0 <= n <= 100,000
    n_max = 100_000
    covered = bytearray(n_max + 1)
    bijection_checks = 0
    bijection_failures = 0

    # Generate all x, y, z with p4(x) + p5(y) + p6(z) <= n_max
    xs = []
    x = 0
    while x * x <= n_max:
        xs.append(x * x)
        x += 1
    ys = []
    y = 0
    while (3 * y * y - y) // 2 <= n_max:
        ys.append((3 * y * y - y) // 2)
        y += 1
    zs = []
    z = 0
    while 2 * z * z - z <= n_max:
        zs.append(2 * z * z - z)
        z += 1

    for z_idx, pz in enumerate(zs):
        rem_z = n_max - pz
        for y_idx, py in enumerate(ys):
            if py > rem_z:
                break
            rem_zy = rem_z - py
            for x_idx, px in enumerate(xs):
                if px > rem_zy:
                    break
                n = px + py + pz
                s, t, u = sphere_forward(x_idx, y_idx, z_idx)
                bijection_checks += 1
                if s * s + t * t + u * u != 2 * (6 * n + 1):
                    bijection_failures += 1
                elif not (s - t + 1 >= 0 and (s - t + 1) % 6 == 0 and
                          s + t - 2 * u + 3 >= 0 and (s + t - 2 * u + 3) % 12 == 0 and
                          s + t + u >= 0 and (s + t + u) % 6 == 0):
                    bijection_failures += 1
                elif sphere_inverse(s, t, u) != (x_idx, y_idx, z_idx):
                    bijection_failures += 1
                covered[n] = 1

    m3_missing = [i for i in range(n_max + 1) if covered[i] == 0]

    # 1b. Minimal Weyl-to-octant rotation covers for d = 49 (0-split) and d = 35 (2-way split)
    all_res = [
        (a, b, c)
        for a in range(12)
        for b in range(12)
        for c in range(12)
        if (a * a + b * b + c * c) % 12 == 2
    ]
    assert len(all_res) == 288

    rays_full = [(1, 0, 0), (1, 1, 0), (1, 1, 1)]
    mats49_all = euler_mats_for_d(49)
    good49 = [R for R in mats49_all if maps_rays_to_octant(R, rays_full)]
    cov49, count49 = greedy_cover(good49, all_res)
    assert count49 == 288

    rays_35a = [(1, 0, 0), (2, 1, 0), (1, 1, 1)]
    rays_35b = [(2, 1, 0), (1, 1, 0), (1, 1, 1)]
    mats35_all = euler_mats_for_d(35)
    good35a = [R for R in mats35_all if maps_rays_to_octant(R, rays_35a)]
    good35b = [R for R in mats35_all if maps_rays_to_octant(R, rays_35b)]
    cov35a, count35a = greedy_cover(good35a, all_res)
    cov35b, count35b = greedy_cover(good35b, all_res)
    assert count35a == 288 and count35b == 288

    # Double-check orthogonality and ray positivity for every chosen matrix
    for R in cov49:
        Rt = tuple(tuple(row) for row in R)
        assert is_orth_sim(Rt, 49) and maps_rays_to_octant(Rt, rays_full)
    for R in cov35a:
        Rt = tuple(tuple(row) for row in R)
        assert is_orth_sim(Rt, 35) and maps_rays_to_octant(Rt, rays_35a)
    for R in cov35b:
        Rt = tuple(tuple(row) for row in R)
        assert is_orth_sim(Rt, 35) and maps_rays_to_octant(Rt, rays_35b)

    # 1c. Empirical test on k in [0..10,000] for both progressions
    k_max = 10_000
    emp49_fails = 0
    emp35_fails = 0
    for k in range(k_max + 1):
        M = 6 * k + 1
        s0, t0, u0 = sum_three_squares_fast(2 * M)
        # d = 49 -> n = 2401 * k + 400 -> 6n + 1 = 49^2 * (6k + 1)
        hit49 = False
        for R in cov49:
            Rt = tuple(tuple(row) for row in R)
            if hits_congruence(Rt, (s0, t0, u0)):
                s, t, u = mat_mul_vec(Rt, (s0, t0, u0))
                x, y, z = sphere_inverse(s, t, u)
                if x * x + (3 * y * y - y) // 2 + (2 * z * z - z) == 2401 * k + 400:
                    hit49 = True
                    break
        if not hit49:
            emp49_fails += 1

        # d = 35 -> n = 1225 * k + 204 -> 6n + 1 = 35^2 * (6k + 1)
        chosen35 = cov35a if (s0 - t0 >= t0 - u0) else cov35b
        hit35 = False
        for R in chosen35:
            Rt = tuple(tuple(row) for row in R)
            if hits_congruence(Rt, (s0, t0, u0)):
                s, t, u = mat_mul_vec(Rt, (s0, t0, u0))
                x, y, z = sphere_inverse(s, t, u)
                if x * x + (3 * y * y - y) // 2 + (2 * z * z - z) == 1225 * k + 204:
                    hit35 = True
                    break
        if not hit35:
            emp35_fails += 1

    elapsed = time.perf_counter() - t_start
    return {
        "n_max": n_max,
        "bijection_checks": bijection_checks,
        "bijection_failures": bijection_failures,
        "m3_zero_rem_missing_count": len(m3_missing),
        "m3_zero_rem_missing_sample": m3_missing[:10],
        "valid_mod12_residues": len(all_res),
        "cover_d49": {
            "d": 49,
            "modulus": 2401,
            "offset": 400,
            "density": 1.0 / 2401,
            "split_type": "0-split_weyl",
            "rays": [list(r) for r in rays_full],
            "total_weyl_to_octant_candidates": len(good49),
            "covered_mod12": count49,
            "matrix_count": len(cov49),
            "matrices": cov49,
            "empirical_k_max": k_max,
            "empirical_failures": emp49_fails,
        },
        "cover_d35": {
            "d": 35,
            "modulus": 1225,
            "offset": 204,
            "density": 1.0 / 1225,
            "split_type": "2-way_weyl_split",
            "rays_a": [list(r) for r in rays_35a],
            "rays_b": [list(r) for r in rays_35b],
            "total_candidates_a": len(good35a),
            "total_candidates_b": len(good35b),
            "covered_mod12_a": count35a,
            "covered_mod12_b": count35b,
            "matrix_count_a": len(cov35a),
            "matrix_count_b": len(cov35b),
            "matrices_a": cov35a,
            "matrices_b": cov35b,
            "empirical_k_max": k_max,
            "empirical_failures": emp35_fails,
        },
        "combined_union_density": 1.0 / 1225 + 1.0 / 2401 - 1.0 / (25 * 49 * 49),
        "elapsed_sec": round(elapsed, 3),
    }


def run_probe_2() -> Dict[str, Any]:
    t_start = time.perf_counter()
    checked_pairs = 0
    checked_triples = 0
    failures = 0
    sample_stats = []

    for m in range(12, 101):
        a, b, c = m - 1, m, m + 1
        C_m = b * c * (a - 2) ** 2 + a * c * (b - 2) ** 2 + a * b * (c - 2) ** 2
        eight_abc = 8 * a * b * c
        for d in [3, 5, 7]:
            if m < d * d + 2:
                continue
            if math.gcd(d, a * b * c) != 1:
                continue
            checked_pairs += 1
            d2 = d * d
            inv = pow(eight_abc, -1, d2)
            pair_fails = 0
            for n in range(5001):
                r = (n + inv * C_m) % d2
                checked_triples += 1
                if not (0 <= r <= m - 3 and (eight_abc * (n - r) + C_m) % d2 == 0):
                    failures += 1
                    pair_fails += 1
            if m in (12, 27, 52, 100):
                sample_stats.append({"m": m, "d": d, "d_sq": d2, "C_m": C_m, "fails": pair_fails})

    elapsed = time.perf_counter() - t_start
    return {
        "m_range": [12, 100],
        "d_values": [3, 5, 7],
        "n_range": [0, 5000],
        "checked_m_d_pairs": checked_pairs,
        "checked_m_d_n_triples": checked_triples,
        "failures": failures,
        "sample_stats": sample_stats,
        "elapsed_sec": round(elapsed, 3),
    }


def canonical_triples(Q: int) -> List[Tuple[int, int, int]]:
    out = []
    a = 0
    while tri(a) <= Q:
        if a != 1:
            rem1 = Q - tri(a)
            b = 0
            while b <= a and tri(b) <= rem1:
                if b != 1:
                    rem2 = rem1 - tri(b)
                    if rem2 == 0:
                        out.append((a, b, 0))
                    else:
                        c = (math.isqrt(1 + 8 * rem2) + 1) // 2
                        if c <= b and c != 1 and tri(c) == rem2:
                            out.append((a, b, c))
                b += 1
        a += 1
    return out


def zcount(a: int, b: int, c: int) -> int:
    return (1 if a == 0 else 0) + (1 if b == 0 else 0) + (1 if c == 0 else 0)


def run_probe_3() -> Dict[str, Any]:
    t_start = time.perf_counter()
    # 3a. Exact Lean Canonical overlap failure sweep for t in [1..8], Q in [1..500]
    cache: Dict[int, List[Tuple[int, int, int]]] = {Q: canonical_triples(Q) for Q in range(1, 502)}
    overlap_by_t = []
    for t in range(1, 9):
        fails = []
        for Q in range(1, 501):
            bad = False
            for a, b, c in cache[Q]:
                f = (tri(a) - tri(c)) + (a + b + c) + zcount(a, b, c)
                for a2, b2, c2 in cache[Q + 1]:
                    if (a2 + b2 + c2) + (2 + t) > (tri(a2) - tri(c2)) + f:
                        bad = True
                        break
                if bad:
                    break
            if bad:
                fails.append(Q)
        overlap_by_t.append({
            "t": t,
            "max_fail_Q": max(fails) if fails else -1,
            "fail_count": len(fails),
            "fails": fails,
            "algebraic_Q0": 3 * tri(4 * t + 9) + 1,
        })

    # 3b. Quintic (t = 2) buffer-squaring bounds for m in [12..200]
    smallest_m_div32 = None
    quintic_rows = []
    quintic_all_ge_40_pass = True
    for m in range(12, 201):
        L = 3 * m
        U0 = (m - 1) * (m - 4)
        if U0 < L:
            continue
        X1 = (U0 - L) // (m + 3) + 1
        while X1 > 0 and (m + 2) * (X1 - 1) + 1 > U0 - L:
            X1 -= 1
        U1 = poly(m + 4, X1) + U0
        X2 = (U1 - L) // (m + 4) + 1
        while X2 > 0 and (m + 3) * (X2 - 1) + 1 > U1 - L:
            X2 -= 1
        U2 = poly(m + 5, X2) + U1
        X3 = (U2 - L) // (m + 5) + 1
        while X3 > 0 and (m + 4) * (X3 - 1) + 1 > U2 - L:
            X3 -= 1
        U3 = poly(m + 6, X3) + U2
        target = m ** 5 // 32
        if U2 >= target and smallest_m_div32 is None:
            smallest_m_div32 = m
        if m >= 40 and U2 < target:
            quintic_all_ge_40_pass = False
        if m in (12, 20, 30, 39, 40, 50, 80, 100, 150, 200):
            quintic_rows.append({
                "m": m,
                "L": L,
                "U0": U0,
                "X1": X1,
                "U1": U1,
                "X2": X2,
                "U2": U2,
                "U3": U3,
                "m5_div_32": target,
                "U2_over_m5": round(U2 / (m ** 5), 6),
            })

    # 3c. General degree tower invariant verification for t in [1..4]
    tower_checks = []
    for t in range(1, 5):
        m = max(128, 16 * (4 * t + 10) ** 2)
        Q0 = 3 * tri(4 * t + 9) + 1
        # Upper bound on L_t = Bmin(m, a0, b0, c0) <= (m + 3) * Q0
        L_bound = (m + 3) * Q0
        U0 = (m - 1) * (m - 2 - t)
        gap = U0 - L_bound
        inv0 = 32 * m * (m // 64) ** (2 ** 0)
        assert gap >= inv0, f"Base invariant failed for t={t}: gap={gap} < inv0={inv0}"
        U = U0
        step_ok = True
        for j in range(t):
            X = (U - L_bound) // (2 * m)
            assert (m + 3 + j - 1) * (X - 1) + 1 <= U - L_bound
            U_next = poly(m + 3 + j + 1, X) + U
            inv_next = 32 * m * (m // 64) ** (2 ** (j + 1))
            if U_next - L_bound < inv_next:
                step_ok = False
            U = U_next
        tower_checks.append({
            "t": t,
            "m_min": m,
            "Q0": Q0,
            "L_bound": L_bound,
            "U0": U0,
            "degree": 2 ** t + 1,
            "invariant_pass": step_ok,
        })

    elapsed = time.perf_counter() - t_start
    return {
        "overlap_by_t": overlap_by_t,
        "quintic_smallest_m_for_m5_div_32": smallest_m_div32,
        "quintic_all_m_ge_40_pass": quintic_all_ge_40_pass,
        "quintic_samples": quintic_rows,
        "tower_invariant_checks": tower_checks,
        "elapsed_sec": round(elapsed, 3),
    }


def main() -> None:
    t_start = time.perf_counter()
    p1 = run_probe_1()
    p2 = run_probe_2()
    p3 = run_probe_3()
    payload = {
        "problem": "OeisA160324.phase4_square_divisors_recon",
        "author": "Jeff Yong Kah Fai (杨家辉)",
        "github": "yongkahfai",
        "probe1_m3_sphere_and_rotations": p1,
        "probe2_forced_square_divisors": p2,
        "probe3_buffer_squaring_tower": p3,
        "total_elapsed_sec": round(time.perf_counter() - t_start, 3),
    }
    print(json.dumps(payload, ensure_ascii=False))


if __name__ == "__main__":
    main()
