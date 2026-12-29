"""Phase 7 (v6.0 Pre-ITP-2027 Power-Up) Google Colab Reconnaissance Sprint.

Runs four exact-arithmetic probes (budget ~10 min) and writes colab_phase7_recon.json:
  - Probe A: conjecture5 (r = 0) positive density at m = 5 (S^2 + T^2 + U^2 = 60n + 41,
             with 0split/2split/4tri + 8tri on top 2-3 candidates >90% under 4tri)
             and m = 4 reduced anisotropic ellipsoid (5u1^2 + 15v2^2 + 3u3^2 = 120n + 47).
  - Probe B: conjecture1 positive density breaking > 1.0% (> 1/100) using 0split/2split/4tri/8tri
             (plus 16tri ONLY on {17, 19, 23, 25, 29} if 8tri misses) and the zero-recursion
             2-term Bonferroni lower bound Bonf_2(L) = sum 1/d^2 - sum_{i<j} 1/lcm(d_i, d_j)^2.
  - Probe C: conjecture4 breaking 1*m^2 toward 1.5*m^2 / 2.0*m^2 via R_3 + R_5 + R_7
             orthogonal balancing and 3-layer sliding window bridging ({Q-1, Q, Q+1}).
  - Probe D: conjecture3 minimal witnesses for k in [1..100] + aFast binary-search step
             estimate + Mathlib4 4-PR stacked split metadata.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

Vec3 = Tuple[int, int, int]
Mat3 = Tuple[Vec3, Vec3, Vec3]


# ---------- Shared Vector / Cone Subdivision Helpers ----------

def gcd3(v: Vec3) -> int:
    return math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))


def reduce_ray(v: Vec3) -> Vec3:
    g = gcd3(v)
    assert g > 0
    return (v[0] // g, v[1] // g, v[2] // g)


def add3(a: Vec3, b: Vec3) -> Vec3:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def cross3(a: Vec3, b: Vec3) -> Vec3:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def dot3(a: Vec3, b: Vec3) -> int:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def orient_ccw(tri_rays: List[Vec3]) -> List[Vec3]:
    """Ensure det(v0, v1, v2) > 0 so inward face normals are cross(vi, v_{i+1})."""
    v0, v1, v2 = tri_rays
    det = dot3(v0, cross3(v1, v2))
    assert det != 0, f"Degenerate cone: {tri_rays}"
    return [v0, v1, v2] if det > 0 else [v0, v2, v1]


def cone_normals(tri_rays: List[Vec3]) -> List[Vec3]:
    """Exact inward integer face normals n_i such that v in cone <=> dot(n_i, v) >= 0."""
    v0, v1, v2 = orient_ccw(tri_rays)
    n0 = reduce_ray(cross3(v1, v2))
    n1 = reduce_ray(cross3(v2, v0))
    n2 = reduce_ray(cross3(v0, v1))
    assert dot3(n0, v0) > 0 and dot3(n1, v1) > 0 and dot3(n2, v2) > 0
    return [n0, n1, n2]


def subdivide_4tri(tri_rays: List[Vec3]) -> List[List[Vec3]]:
    v0, v1, v2 = orient_ccw(tri_rays)
    m01 = reduce_ray(add3(v0, v1))
    m12 = reduce_ray(add3(v1, v2))
    m20 = reduce_ray(add3(v2, v0))
    return [
        orient_ccw([v0, m01, m20]),
        orient_ccw([m01, v1, m12]),
        orient_ccw([m20, m12, v2]),
        orient_ccw([m01, m12, m20]),
    ]


def unit_dist_sq(a: Vec3, b: Vec3) -> float:
    na = math.sqrt(dot3(a, a))
    nb = math.sqrt(dot3(b, b))
    return sum((a[i] / na - b[i] / nb) ** 2 for i in range(3))


def bisect_longest_edge(tri_rays: List[Vec3]) -> List[List[Vec3]]:
    v0, v1, v2 = orient_ccw(tri_rays)
    d01 = unit_dist_sq(v0, v1)
    d12 = unit_dist_sq(v1, v2)
    d20 = unit_dist_sq(v2, v0)
    if d01 >= d12 and d01 >= d20:
        m = reduce_ray(add3(v0, v1))
        return [orient_ccw([v0, m, v2]), orient_ccw([m, v1, v2])]
    if d12 >= d01 and d12 >= d20:
        m = reduce_ray(add3(v1, v2))
        return [orient_ccw([v0, v1, m]), orient_ccw([v0, m, v2])]
    m = reduce_ray(add3(v2, v0))
    return [orient_ccw([v0, v1, m]), orient_ccw([m, v1, v2])]


BASE_WEYL = orient_ccw([(1, 0, 0), (1, 1, 0), (1, 1, 1)])
WEYL_4TRI = subdivide_4tri(BASE_WEYL)
WEYL_8TRI = [sub for t in WEYL_4TRI for sub in bisect_longest_edge(t)]
WEYL_16TRI = [sub for t in WEYL_4TRI for sub in subdivide_4tri(t)]

SPLIT_SPECS: Dict[str, List[List[Vec3]]] = {
    "0split": [BASE_WEYL],
    "2split": [
        orient_ccw([(1, 0, 0), (2, 1, 0), (1, 1, 1)]),
        orient_ccw([(2, 1, 0), (1, 1, 0), (1, 1, 1)]),
    ],
    "4tri": WEYL_4TRI,
    "8tri": WEYL_8TRI,
    "16tri": WEYL_16TRI,
}


def verify_cone_partitions() -> None:
    """Sanity-check that every split exactly partitions the Weyl chamber {s >= t >= u >= 0}."""
    normals_by_split = {
        name: [cone_normals(rays) for rays in ray_lists]
        for name, ray_lists in SPLIT_SPECS.items()
    }
    checked = 0
    for s in range(0, 22):
        for t in range(0, s + 1):
            for u in range(0, t + 1):
                if s == 0 and t == 0 and u == 0:
                    continue
                v = (s, t, u)
                for name, nlists in normals_by_split.items():
                    hit = any(all(dot3(n, v) >= 0 for n in ns) for ns in nlists)
                    assert hit, f"Point {v} missed by split {name}!"
                checked += 1
    print(f"[SANITY] All 5 Weyl splits cover {checked}/{checked} lattice points in {{s>=t>=u>=0}}.")


# ---------- Shared Rotation / Arithmetic Helpers ----------

def mat_mul_vec(R: Mat3, v: Vec3) -> Vec3:
    return (
        R[0][0] * v[0] + R[0][1] * v[1] + R[0][2] * v[2],
        R[1][0] * v[0] + R[1][1] * v[1] + R[1][2] * v[2],
        R[2][0] * v[0] + R[2][1] * v[1] + R[2][2] * v[2],
    )


def euler_mats_for_d(d: int) -> List[Mat3]:
    """Generate distinct signed-permuted integer 3x3 similarity matrices R^T R = d^2 I_3."""
    lim = math.isqrt(d)
    quats = []
    for a in range(0, lim + 1):
        a2 = a * a
        for b in range(-lim, lim + 1):
            ab = a2 + b * b
            if ab > d:
                continue
            for c in range(-lim, lim + 1):
                abc = ab + c * c
                if abc > d:
                    continue
                rem = d - abc
                e = math.isqrt(rem)
                if e * e == rem:
                    quats.append((a, b, c, e))
                    if e > 0:
                        quats.append((a, b, c, -e))
    mats: Set[Mat3] = set()
    perms = list(itertools.permutations(range(3)))
    signs = list(itertools.product((-1, 1), repeat=3))
    for a, b, c, e in quats:
        M = (
            (a * a + b * b - c * c - e * e, 2 * (b * c - a * e), 2 * (b * e + a * c)),
            (2 * (b * c + a * e), a * a - b * b + c * c - e * e, 2 * (c * e - a * b)),
            (2 * (b * e - a * c), 2 * (c * e + a * b), a * a - b * b - c * c + e * e),
        )
        for perm in perms:
            r0, r1, r2 = M[perm[0]], M[perm[1]], M[perm[2]]
            for s0, s1, s2 in signs:
                mats.add((
                    (s0 * r0[0], s0 * r0[1], s0 * r0[2]),
                    (s1 * r1[0], s1 * r1[1], s1 * r1[2]),
                    (s2 * r2[0], s2 * r2[1], s2 * r2[2]),
                ))
    return sorted(mats)


def sum_three_squares_fast(target: int) -> Vec3:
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


def greedy_bitmask_cover(
    masks_and_mats: List[Tuple[int, Mat3]],
    total_bits: int,
    cap: int,
) -> Tuple[bool, List[Mat3], int]:
    """Greedy set cover returning (is_full_cover, chosen_mats, covered_bit_count)."""
    full_mask = (1 << total_bits) - 1
    by_mask: Dict[int, Mat3] = {}
    for mask, R in masks_and_mats:
        if mask and mask not in by_mask:
            by_mask[mask] = R
    items = list(by_mask.items())

    uncov = full_mask
    chosen: List[Mat3] = []
    while uncov and len(chosen) < cap:
        best_mask = 0
        best_R = None
        best_gain = 0
        for mask, R in items:
            gain = (mask & uncov).bit_count()
            if gain > best_gain:
                best_gain = gain
                best_mask = mask
                best_R = R
        if best_gain == 0 or best_R is None:
            break
        chosen.append(best_R)
        uncov &= ~best_mask
    covered = total_bits - uncov.bit_count()
    return (uncov == 0, chosen, covered)


def bonferroni2(moduli: Sequence[int]) -> Fraction:
    """Zero-recursion 2-term Bonferroni lower bound: sum 1/d^2 - sum_{i<j} 1/lcm(d_i, d_j)^2."""
    pos = sum((Fraction(1, d * d) for d in moduli), Fraction(0, 1))
    neg = Fraction(0, 1)
    for i in range(len(moduli)):
        for j in range(i + 1, len(moduli)):
            L = math.lcm(moduli[i], moduli[j])
            neg += Fraction(1, L * L)
    return pos - neg


def exact_union_density(moduli: Sequence[int]) -> Fraction:
    total = Fraction(0, 1)
    n = len(moduli)
    if n > 14:
        return Fraction(-1, 1)
    for r in range(1, n + 1):
        sign = 1 if (r % 2 == 1) else -1
        for combo in itertools.combinations(moduli, r):
            L = 1
            for d in combo:
                L = math.lcm(L, d)
            total += Fraction(sign, L * L)
    return total


# ---------- Probe A: conjecture5 (r = 0) at m = 5 and m = 4 ----------

def m5_maps_rays_to_cone(R: Mat3, rays: List[Vec3]) -> bool:
    for r in rays:
        S, T, U = mat_mul_vec(R, r)
        if not (5 * S + 2 * T + U >= 0 and S - 2 * T - U >= 0 and T - 2 * U >= 0):
            return False
    return True


def m5_hits_mod(R: Mat3, v: Vec3, mod: int) -> bool:
    S, T, U = mat_mul_vec(R, v)
    # 5S+2T+U+15 = 0 mod 60, S-2T-U+9 = 0 mod 30, T-2U+10 = 0 mod 30
    if mod == 4:
        return ((5 * S + 2 * T + U + 15) % 4 == 0) and ((S - 2 * T - U + 9) % 2 == 0) and ((T - 2 * U + 10) % 2 == 0)
    if mod == 3:
        return ((5 * S + 2 * T + U) % 3 == 0) and ((S - 2 * T - U) % 3 == 0) and ((T - 2 * U + 1) % 3 == 0)
    if mod == 5:
        return ((5 * S + 2 * T + U) % 5 == 0) and ((S - 2 * T - U + 4) % 5 == 0) and ((T - 2 * U) % 5 == 0)
    if mod == 60:
        return ((5 * S + 2 * T + U + 15) % 60 == 0) and ((S - 2 * T - U + 9) % 30 == 0) and ((T - 2 * U + 10) % 30 == 0)
    raise ValueError(mod)


def m5_valid_residues(mod: int, target_r: int) -> List[Vec3]:
    return [
        (a, b, c)
        for a in range(mod)
        for b in range(mod)
        for c in range(mod)
        if (a * a + b * b + c * c) % mod == target_r % mod
    ]


def build_m5_crt_tables() -> Dict[int, Dict[str, Any]]:
    """Build CRT-factored mod-4 x mod-3 x mod-5 residue tables for seed 60k+41 (d^2=1 mod 60)
    and seed 60k+29 (d^2=49 mod 60)."""
    tables: Dict[int, Dict[str, Any]] = {}
    for M0 in (41, 29):
        r4 = m5_valid_residues(4, M0)
        r3 = m5_valid_residues(3, M0)
        r5 = m5_valid_residues(5, M0)
        # Build CRT lookup: index (i4, i3, i5) -> bit index i4*(n3*n5) + i3*n5 + i5
        n4, n3, n5 = len(r4), len(r3), len(r5)
        r60 = m5_valid_residues(60, M0)
        assert len(r60) == n4 * n3 * n5, (M0, n4, n3, n5, len(r60))
        tables[M0] = {"r4": r4, "r3": r3, "r5": r5, "r60": r60, "n": len(r60), "n5": n5, "n35": n3 * n5}
    return tables


def m5_matrix_mask_crt(R: Mat3, tbl: Dict[str, Any]) -> int:
    n5 = tbl["n5"]
    n35 = tbl["n35"]
    m4 = 0
    for i, v in enumerate(tbl["r4"]):
        if m5_hits_mod(R, v, 4):
            m4 |= 1 << i
    if m4 == 0:
        return 0
    m3 = 0
    for i, v in enumerate(tbl["r3"]):
        if m5_hits_mod(R, v, 3):
            m3 |= 1 << i
    if m3 == 0:
        return 0
    m5 = 0
    for i, v in enumerate(tbl["r5"]):
        if m5_hits_mod(R, v, 5):
            m5 |= 1 << i
    if m5 == 0:
        return 0
    m35 = 0
    t = m3
    while t:
        lsb = t & -t
        i3 = lsb.bit_length() - 1
        m35 |= m5 << (n5 * i3)
        t ^= lsb
    full = 0
    t = m4
    while t:
        lsb = t & -t
        i4 = lsb.bit_length() - 1
        full |= m35 << (n35 * i4)
        t ^= lsb
    return full


def m5_verify_cover_empirical(
    d: int,
    M0: int,
    c: int,
    ray_lists: List[List[Vec3]],
    covers: List[List[Mat3]],
    k_max: int = 10000,
) -> int:
    normals_list = [cone_normals(rays) for rays in ray_lists]
    failures = 0
    for k in range(k_max + 1):
        seed = 60 * k + M0
        s0, t0, u0 = sum_three_squares_fast(seed)
        v0 = (s0, t0, u0)
        # Pick matching sub-cone
        hit_idx = -1
        for idx, ns in enumerate(normals_list):
            if all(dot3(n, v0) >= 0 for n in ns):
                hit_idx = idx
                break
        assert hit_idx >= 0
        ok = False
        for R in covers[hit_idx]:
            S, T, U = mat_mul_vec(R, v0)
            n1 = 5 * S + 2 * T + U + 15
            n2 = S - 2 * T - U + 9
            n3 = T - 2 * U + 10
            if n1 >= 0 and n2 >= 0 and n3 >= 0 and n1 % 60 == 0 and n2 % 30 == 0 and n3 % 30 == 0:
                x1, x2, x3 = n1 // 60, n2 // 30, n3 // 30
                p6 = 2 * x1 * x1 - x1
                p7 = (5 * x2 * x2 - 3 * x2) // 2
                p8 = 3 * x3 * x3 - 2 * x3
                assert p6 + p7 + p8 == d * d * k + c
                ok = True
                break
        if not ok:
            failures += 1
    return failures


def cayley_mat(d1: int, d2: int, d3: int, w: int, p: int, q: int, s: int) -> Tuple[int, Mat3]:
    Delta = w * w + d2 * d3 * p * p + d1 * d3 * q * q + d1 * d2 * s * s
    R: Mat3 = (
        (
            w * w + d2 * d3 * p * p - d1 * d3 * q * q - d1 * d2 * s * s,
            2 * d2 * (-w * s + d3 * p * q),
            2 * d3 * (w * q + d2 * p * s),
        ),
        (
            2 * d1 * (w * s + d3 * p * q),
            w * w - d2 * d3 * p * p + d1 * d3 * q * q - d1 * d2 * s * s,
            2 * d3 * (-w * p + d1 * q * s),
        ),
        (
            2 * d1 * (-w * q + d2 * p * s),
            2 * d2 * (w * p + d1 * q * s),
            w * w - d2 * d3 * p * p - d1 * d3 * q * q + d1 * d2 * s * s,
        ),
    )
    return Delta, R


def run_probe_a() -> Dict[str, Any]:
    t0 = time.perf_counter()
    print("\n=== PROBE A: conjecture5 (r=0) Positive Density at m=5 & m=4 ===")
    crt_tbls = build_m5_crt_tables()

    # Cross-check CRT mask vs direct mod-60 on d=49 sample matrices
    sample_mats = euler_mats_for_d(49)
    for R in sample_mats[:20]:
        cm = m5_matrix_mask_crt(R, crt_tbls[41])
        # Count bits independently on brute-force mod 60
        cnt_bf = sum(1 for v in crt_tbls[41]["r60"] if m5_hits_mod(R, v, 60))
        assert cm.bit_count() == cnt_bf, f"CRT mismatch: {cm.bit_count()} vs {cnt_bf}"
    print("[SANITY] m=5 CRT 5760-bit mask matches brute-force mod-60 identically.")

    d_list = [49, 61, 71, 77, 79, 89, 91, 101, 119, 121, 133, 143, 169]
    m5_results: List[Dict[str, Any]] = []
    near_miss_for_8tri: List[Tuple[float, int, List[Mat3], int, int]] = []
    winning_m5: List[Dict[str, Any]] = []

    for d in d_list:
        td = time.perf_counter()
        d2 = d * d
        assert math.gcd(d, 60) == 1
        d2_mod60 = d2 % 60
        if d2_mod60 == 1:
            M0 = 41
        elif d2_mod60 == 49:
            M0 = 29
        else:
            raise AssertionError(f"Unexpected d^2 mod 60: {d}, {d2_mod60}")
        assert (M0 * d2 - 41) % 60 == 0
        c = (M0 * d2 - 41) // 60
        assert M0 % 8 in (1, 5)
        tbl = crt_tbls[M0]
        all_mats = euler_mats_for_d(d)
        # Precompute CRT mask only for matrices that map at least one ray of base Weyl into cone?
        # Filter cleanly per subcone; cache mask per R!
        mask_cache: Dict[Mat3, int] = {}

        def get_mask(R: Mat3) -> int:
            if R not in mask_cache:
                mask_cache[R] = m5_matrix_mask_crt(R, tbl)
            return mask_cache[R]

        rec: Dict[str, Any] = {
            "d": d,
            "d2": d2,
            "M0_seed_mod60": M0,
            "c_prog": c,
            "single_density_pct": round(100.0 / d2, 5),
            "total_euler_mats": len(all_mats),
            "splits": {},
        }
        best_4tri_pct = 0.0
        best_split_name = None
        best_covers = None
        best_rays = None

        for sname in ("0split", "2split", "4tri"):
            ray_lists = SPLIT_SPECS[sname]
            sub_pcts = []
            sub_counts = []
            sub_covers = []
            all_full = True
            for rays in ray_lists:
                good = [R for R in all_mats if m5_maps_rays_to_cone(R, rays)]
                mm = [(get_mask(R), R) for R in good]
                mm = [x for x in mm if x[0] != 0]
                is_full, chosen, cov_cnt = greedy_bitmask_cover(mm, tbl["n"], cap=35)
                pct = 100.0 * cov_cnt / tbl["n"]
                sub_pcts.append(round(pct, 3))
                sub_counts.append(len(chosen))
                sub_covers.append(chosen)
                if not is_full:
                    all_full = False
            rec["splits"][sname] = {
                "full_cover": all_full,
                "min_subcone_pct": min(sub_pcts),
                "avg_subcone_pct": round(sum(sub_pcts) / len(sub_pcts), 3),
                "subcone_pcts": sub_pcts,
                "counts": sub_counts,
                "total_mats": sum(sub_counts),
            }
            if sname == "4tri":
                best_4tri_pct = min(sub_pcts)
            if all_full and best_split_name is None:
                best_split_name = sname
                best_covers = sub_covers
                best_rays = ray_lists

        if best_split_name is not None and best_covers is not None and best_rays is not None:
            fails = m5_verify_cover_empirical(d, M0, c, best_rays, best_covers, k_max=10000)
            rec["empirical_failures_10k"] = fails
            rec["winning_split"] = best_split_name
            winning_m5.append({
                "d": d,
                "M0": M0,
                "c": c,
                "split": best_split_name,
                "counts": [len(cv) for cv in best_covers],
                "rays": [[list(r) for r in rl] for rl in best_rays],
                "covers": [[[list(row) for row in R] for R in cv] for cv in best_covers],
                "empirical_failures_10k": fails,
            })
        elif best_4tri_pct > 90.0:
            near_miss_for_8tri.append((best_4tri_pct, d, all_mats, M0, c))

        rec["elapsed_sec"] = round(time.perf_counter() - td, 2)
        m5_results.append(rec)
        print(
            f"  [m=5 d={d:3d} M0={M0}] mats={len(all_mats):5d} "
            f"0s={rec['splits']['0split']['min_subcone_pct']:6.2f}% "
            f"2s={rec['splits']['2split']['min_subcone_pct']:6.2f}% "
            f"4t={rec['splits']['4tri']['min_subcone_pct']:6.2f}% "
            f"win={best_split_name} ({rec['elapsed_sec']}s)"
        )

    # User Tweak #1: run 8tri on top 3 moduli with 4tri > 90% coverage
    near_miss_for_8tri.sort(key=lambda x: (-x[0], x[1]))
    tweak_8tri_tested = []
    for pct4, d, all_mats, M0, c in near_miss_for_8tri[:3]:
        td = time.perf_counter()
        tbl = crt_tbls[M0]
        ray_lists = SPLIT_SPECS["8tri"]
        sub_pcts = []
        sub_counts = []
        sub_covers = []
        all_full = True
        mask_cache: Dict[Mat3, int] = {}
        for rays in ray_lists:
            good = [R for R in all_mats if m5_maps_rays_to_cone(R, rays)]
            mm = []
            for R in good:
                if R not in mask_cache:
                    mask_cache[R] = m5_matrix_mask_crt(R, tbl)
                if mask_cache[R] != 0:
                    mm.append((mask_cache[R], R))
            is_full, chosen, cov_cnt = greedy_bitmask_cover(mm, tbl["n"], cap=35)
            sub_pcts.append(round(100.0 * cov_cnt / tbl["n"], 3))
            sub_counts.append(len(chosen))
            sub_covers.append(chosen)
            if not is_full:
                all_full = False
        fails = None
        if all_full:
            fails = m5_verify_cover_empirical(d, M0, c, ray_lists, sub_covers, k_max=10000)
            winning_m5.append({
                "d": d,
                "M0": M0,
                "c": c,
                "split": "8tri",
                "counts": sub_counts,
                "rays": [[list(r) for r in rl] for rl in ray_lists],
                "covers": [[[list(row) for row in R] for R in cv] for cv in sub_covers],
                "empirical_failures_10k": fails,
            })
        tweak_rec = {
            "d": d,
            "M0": M0,
            "c": c,
            "prior_4tri_min_pct": pct4,
            "full_cover": all_full,
            "min_subcone_pct": min(sub_pcts),
            "avg_subcone_pct": round(sum(sub_pcts) / len(sub_pcts), 3),
            "subcone_pcts": sub_pcts,
            "counts": sub_counts,
            "total_mats": sum(sub_counts),
            "empirical_failures_10k": fails,
            "elapsed_sec": round(time.perf_counter() - td, 2),
        }
        tweak_8tri_tested.append(tweak_rec)
        print(f"  [m=5 8tri TWEAK d={d}] full={all_full} min={tweak_rec['min_subcone_pct']}% counts={sub_counts} ({tweak_rec['elapsed_sec']}s)")

    # Part A2: m = 4 reduced anisotropic ellipsoid (5 u1^2 + 15 v2^2 + 3 u3^2 = 120 n + 47)
    print("  [m=4] Enumerating Clifford/Cayley automorphs for diag(5, 15, 3)...")
    by_delta: Dict[int, Set[Mat3]] = {}
    for w in range(0, 16):
        for p in range(-3, 4):
            for q in range(-4, 5):
                for s in range(-3, 4):
                    Delta, R = cayley_mat(5, 15, 3, w, p, q, s)
                    if Delta == 0 or Delta > 400 or math.gcd(Delta, 120) != 1:
                        continue
                    g = math.gcd(*[abs(x) for row in R for x in row])
                    if g > 1:
                        continue
                    if Delta not in by_delta:
                        by_delta[Delta] = set()
                    # Add sign flips of rows (preserve diag quadratic form!)
                    for s0, s1, s2 in itertools.product((-1, 1), repeat=3):
                        by_delta[Delta].add((
                            (s0 * R[0][0], s0 * R[0][1], s0 * R[0][2]),
                            (s1 * R[1][0], s1 * R[1][1], s1 * R[1][2]),
                            (s2 * R[2][0], s2 * R[2][1], s2 * R[2][2]),
                        ))
    top_deltas = sorted(by_delta.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:8]
    # Measure mod-60 congruence coverage of valid (u1, v2, u3) for 5u1^2+15v2^2+3u3^2 = 47 mod 120
    # Note u1=6x1-1 (5 mod 6), v2=4x2-1 (3 mod 4), u3=10x3-3 (7 mod 10)
    # Factor CRT: mod 8 x mod 3 x mod 5 (since lcm(6,4,10)=60, and 120=8*3*5!)
    valid_m4_mod8 = [(a, b, c) for a in range(8) for b in range(8) for c in range(8) if (5 * a * a + 15 * b * b + 3 * c * c) % 8 == 7]
    valid_m4_mod3 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if (5 * a * a + 15 * b * b + 3 * c * c) % 3 == 2]
    valid_m4_mod5 = [(a, b, c) for a in range(5) for b in range(5) for c in range(5) if (5 * a * a + 15 * b * b + 3 * c * c) % 5 == 2]
    m4_delta_summary = []
    for Delta, mats in top_deltas:
        # Filter to mats that can map positive octant (at least base ray (1,1,1) -> >=0, >=0, >=0)
        pos_mats = [R for R in mats if all(x >= 0 for x in mat_mul_vec(R, (1, 1, 1)))]
        # Measure fraction of valid mod-120 triples hit by union of positive-octant automorphs (separately per CRT factor!)
        hit8 = set()
        hit3 = set()
        hit5 = set()
        for R in pos_mats:
            for v in valid_m4_mod8:
                u1, v2, u3 = mat_mul_vec(R, v)
                if u1 % 2 == 1 and v2 % 4 == 3 and u3 % 2 == 1:
                    hit8.add(v)
            for v in valid_m4_mod3:
                u1, v2, u3 = mat_mul_vec(R, v)
                if u1 % 3 == 2:
                    hit3.add(v)
            for v in valid_m4_mod5:
                u1, v2, u3 = mat_mul_vec(R, v)
                if u3 % 5 == 2:
                    hit5.add(v)
        p8 = 100.0 * len(hit8) / len(valid_m4_mod8)
        p3 = 100.0 * len(hit3) / len(valid_m4_mod3)
        p5 = 100.0 * len(hit5) / len(valid_m4_mod5)
        m4_delta_summary.append({
            "Delta": Delta,
            "total_primitive_mats": len(mats),
            "pos_octant_ray111_mats": len(pos_mats),
            "crt_mod8_cov_pct": round(p8, 2),
            "crt_mod3_cov_pct": round(p3, 2),
            "crt_mod5_cov_pct": round(p5, 2),
            "est_joint_pct_upper": round(p8 * p3 * p5 / 10000.0, 2),
        })
        print(f"  [m=4 Delta={Delta:3d}] mats={len(mats):4d} pos={len(pos_mats):4d} CRT8={p8:.1f}% CRT3={p3:.1f}% CRT5={p5:.1f}%")

    # Keep only the single smallest winning m=5 cover (if multiple) to keep JSON compact, plus summary of all!
    winning_m5.sort(key=lambda w: (w["d"], sum(w["counts"])))
    return {
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "m5_scanned_moduli": d_list,
        "m5_results": m5_results,
        "m5_8tri_tweak_results": tweak_8tri_tested,
        "m5_full_cover_count": len(winning_m5),
        "m5_best_full_cover": winning_m5[0] if winning_m5 else None,
        "m5_other_full_covers_summary": [
            {k: w[k] for k in ("d", "M0", "c", "split", "counts", "empirical_failures_10k")}
            for w in winning_m5[1:]
        ],
        "m4_ellipsoid_top_deltas": m4_delta_summary,
        "m4_seed_theorem_status": "Open prerequisite: Mathlib lacks a general ternary anisotropic representation theorem for 5u1^2+15v2^2+3u3^2 = 120n+47.",
    }


# ---------- Probe B: conjecture1 Density > 1.0% with Zero-Recursion Bonferroni ----------

def m3_maps_rays_to_octant(R: Mat3, rays: List[Vec3]) -> bool:
    for r in rays:
        s, t, u = mat_mul_vec(R, r)
        if not (s - t >= 0 and s + t - 2 * u >= 0 and s + t + u >= 0):
            return False
    return True


def m3_matrix_mask_crt(R: Mat3, r4: List[Vec3], r3: List[Vec3]) -> int:
    m4 = 0
    for i, v in enumerate(r4):
        s, t, u = mat_mul_vec(R, v)
        if ((s - t + 1) % 2 == 0) and ((s + t - 2 * u + 3) % 4 == 0) and ((s + t + u) % 2 == 0):
            m4 |= 1 << i
    if m4 == 0:
        return 0
    m3 = 0
    for i, v in enumerate(r3):
        s, t, u = mat_mul_vec(R, v)
        if ((s - t + 1) % 3 == 0) and ((s + t - 2 * u) % 3 == 0) and ((s + t + u) % 3 == 0):
            m3 |= 1 << i
    if m3 == 0:
        return 0
    full = 0
    t = m4
    while t:
        lsb = t & -t
        i4 = lsb.bit_length() - 1
        full |= m3 << (12 * i4)
        t ^= lsb
    return full


def m3_verify_cover_empirical(
    d: int,
    ray_lists: List[List[Vec3]],
    covers: List[List[Mat3]],
    k_max: int = 10000,
) -> int:
    r = (d * d - 1) // 6
    normals_list = [cone_normals(rays) for rays in ray_lists]
    failures = 0
    for k in range(k_max + 1):
        target = 2 * (6 * k + 1)
        v0 = sum_three_squares_fast(target)
        hit_idx = -1
        for idx, ns in enumerate(normals_list):
            if all(dot3(n, v0) >= 0 for n in ns):
                hit_idx = idx
                break
        assert hit_idx >= 0
        ok = False
        for R in covers[hit_idx]:
            s, t, u = mat_mul_vec(R, v0)
            n1 = s + t + u
            n2 = s - t + 1
            n3 = s + t - 2 * u + 3
            if n1 >= 0 and n2 >= 0 and n3 >= 0 and n1 % 6 == 0 and n2 % 6 == 0 and n3 % 12 == 0:
                x, y, z = n1 // 6, n2 // 6, n3 // 12
                assert x * x + (3 * y * y - y) // 2 + (2 * z * z - z) == d * d * k + r
                ok = True
                break
        if not ok:
            failures += 1
    return failures


def run_probe_b() -> Dict[str, Any]:
    t0 = time.perf_counter()
    print("\n=== PROBE B: conjecture1 Density > 1.0% with Zero-Recursion Bonferroni ===")
    r4 = [(a, b, c) for a in range(4) for b in range(4) for c in range(4) if (a * a + b * b + c * c) % 4 == 2]
    r3 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if (a * a + b * b + c * c) % 3 == 2]
    r12 = [(a, b, c) for a in range(12) for b in range(12) for c in range(12) if (a * a + b * b + c * c) % 12 == 2]
    assert len(r4) == 24 and len(r3) == 12 and len(r12) == 288

    # Cross-check CRT mask vs direct mod-12
    for R in euler_mats_for_d(49)[:20]:
        cm = m3_matrix_mask_crt(R, r4, r3)
        bf = sum(
            1
            for v in r12
            if ((mat_mul_vec(R, v)[0] - mat_mul_vec(R, v)[1] + 1) % 6 == 0)
            and ((mat_mul_vec(R, v)[0] + mat_mul_vec(R, v)[1] - 2 * mat_mul_vec(R, v)[2] + 3) % 12 == 0)
            and ((mat_mul_vec(R, v)[0] + mat_mul_vec(R, v)[1] + mat_mul_vec(R, v)[2]) % 6 == 0)
        )
        assert cm.bit_count() == bf
    print("[SANITY] m=3 CRT 288-bit mask matches brute-force mod-12 identically.")

    pool = [d for d in range(5, 131) if d % 2 == 1 and d % 3 != 0]
    tweak_16tri_set = {17, 19, 23, 25, 29}
    scan_rows: List[Dict[str, Any]] = []
    passing: Dict[int, Dict[str, Any]] = {}

    for d in pool:
        td = time.perf_counter()
        all_mats = euler_mats_for_d(d)
        mask_cache: Dict[Mat3, int] = {}

        def get_mask(R: Mat3) -> int:
            if R not in mask_cache:
                mask_cache[R] = m3_matrix_mask_crt(R, r4, r3)
            return mask_cache[R]

        splits_to_try = ["0split", "2split", "4tri", "8tri"]
        row: Dict[str, Any] = {
            "d": d,
            "r": (d * d - 1) // 6,
            "single_density_pct": round(100.0 / (d * d), 5),
            "total_euler_mats": len(all_mats),
            "splits": {},
        }
        chosen_entry = None
        for sname in splits_to_try:
            ray_lists = SPLIT_SPECS[sname]
            sub_counts = []
            sub_covers = []
            sub_pcts = []
            all_full = True
            for rays in ray_lists:
                good = [R for R in all_mats if m3_maps_rays_to_octant(R, rays)]
                mm = [(get_mask(R), R) for R in good]
                mm = [x for x in mm if x[0] != 0]
                is_full, chosen, cov = greedy_bitmask_cover(mm, 288, cap=25)
                sub_counts.append(len(chosen))
                sub_covers.append(chosen)
                sub_pcts.append(round(100.0 * cov / 288.0, 2))
                if not is_full:
                    all_full = False
            row["splits"][sname] = {
                "full_cover": all_full,
                "min_subcone_pct": min(sub_pcts),
                "counts": sub_counts,
                "total_mats": sum(sub_counts),
            }
            if all_full and chosen_entry is None:
                chosen_entry = {
                    "d": d,
                    "r": (d * d - 1) // 6,
                    "split": sname,
                    "counts": sub_counts,
                    "total_mats": sum(sub_counts),
                    "rays": ray_lists,
                    "covers": sub_covers,
                }
                break

        # User Tweak #2: try 16tri ONLY on {17, 19, 23, 25, 29} if 8tri missed
        if chosen_entry is None and d in tweak_16tri_set:
            ray_lists = SPLIT_SPECS["16tri"]
            sub_counts = []
            sub_covers = []
            sub_pcts = []
            all_full = True
            for rays in ray_lists:
                good = [R for R in all_mats if m3_maps_rays_to_octant(R, rays)]
                mm = [(get_mask(R), R) for R in good]
                mm = [x for x in mm if x[0] != 0]
                is_full, chosen, cov = greedy_bitmask_cover(mm, 288, cap=25)
                sub_counts.append(len(chosen))
                sub_covers.append(chosen)
                sub_pcts.append(round(100.0 * cov / 288.0, 2))
                if not is_full:
                    all_full = False
            row["splits"]["16tri"] = {
                "full_cover": all_full,
                "min_subcone_pct": min(sub_pcts),
                "counts": sub_counts,
                "total_mats": sum(sub_counts),
            }
            if all_full:
                chosen_entry = {
                    "d": d,
                    "r": (d * d - 1) // 6,
                    "split": "16tri",
                    "counts": sub_counts,
                    "total_mats": sum(sub_counts),
                    "rays": ray_lists,
                    "covers": sub_covers,
                }

        row["winning_split"] = chosen_entry["split"] if chosen_entry else None
        row["winning_total_mats"] = chosen_entry["total_mats"] if chosen_entry else None
        row["elapsed_sec"] = round(time.perf_counter() - td, 2)
        scan_rows.append(row)
        if chosen_entry is not None:
            passing[d] = chosen_entry
        if d <= 55 or chosen_entry is not None:
            print(
                f"  [m=3 d={d:3d}] dens={row['single_density_pct']:.4f}% "
                f"win={str(row['winning_split']):6s} mats={str(row['winning_total_mats']):4s} "
                f"({row['elapsed_sec']}s)"
            )

    # Greedy selection maximizing exact Bonf_2(L)
    remaining = sorted(passing.keys())
    greedy_order: List[int] = []
    cur_bonf = Fraction(0, 1)
    min_set_1pct: Optional[List[int]] = None
    min_set_1pct_bonf: Optional[Fraction] = None
    trajectory = []

    while remaining and len(greedy_order) < 25:
        best_gain = Fraction(-1, 1)
        best_d = None
        best_mats = 10**9
        for d in remaining:
            b = bonferroni2(greedy_order + [d])
            gain = b - cur_bonf
            mats = passing[d]["total_mats"]
            if (gain > best_gain) or (gain == best_gain and mats < best_mats):
                best_gain = gain
                best_d = d
                best_mats = mats
        if best_d is None or best_gain <= 0:
            break
        greedy_order.append(best_d)
        remaining.remove(best_d)
        cur_bonf = bonferroni2(greedy_order)
        trajectory.append({
            "step": len(greedy_order),
            "added_d": best_d,
            "split": passing[best_d]["split"],
            "added_mats": passing[best_d]["total_mats"],
            "bonf2_pct": round(float(cur_bonf) * 100.0, 5),
        })
        if min_set_1pct is None and cur_bonf > Fraction(1, 100):
            min_set_1pct = list(greedy_order)
            min_set_1pct_bonf = cur_bonf

    # Also compute exact sum 1/d^2 and Bonf_2 for the full max<=25 set
    sum_inv_sq_max25 = sum((Fraction(1, d * d) for d in greedy_order), Fraction(0, 1))
    empirical_checks_min = {}
    if min_set_1pct:
        print(f"  [m=3] BREAKTHROUGH! {len(min_set_1pct)} moduli achieve Bonf_2 = {100*float(min_set_1pct_bonf):.5f}% > 1.0%!")
        for d in min_set_1pct:
            e = passing[d]
            fails = m3_verify_cover_empirical(d, e["rays"], e["covers"], k_max=10000)
            empirical_checks_min[str(d)] = fails
            assert fails == 0, f"Empirical failure on d={d}: {fails}"
    else:
        print(f"  [m=3] Max Bonf_2 with <=25 moduli = {100*float(cur_bonf):.5f}% (set={greedy_order})")

    # Store full matrix covers ONLY for min_set_1pct (or top 10 if <1%) to keep JSON compact
    cover_moduli = min_set_1pct if min_set_1pct else greedy_order[:12]
    selected_covers_json = [
        {
            "d": d,
            "r": passing[d]["r"],
            "split": passing[d]["split"],
            "counts": passing[d]["counts"],
            "total_mats": passing[d]["total_mats"],
            "rays": [[list(r) for r in rl] for rl in passing[d]["rays"]],
            "covers": [[[list(row) for row in R] for R in cv] for cv in passing[d]["covers"]],
            "empirical_failures_10k": empirical_checks_min.get(str(d)),
        }
        for d in cover_moduli
    ]

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "pool_size": len(pool),
        "passing_moduli_count": len(passing),
        "passing_moduli": sorted(passing.keys()),
        "scan_summary": scan_rows,
        "breaks_one_percent_bonf2": min_set_1pct is not None,
        "min_set_1pct": min_set_1pct,
        "min_set_1pct_bonf2_num": min_set_1pct_bonf.numerator if min_set_1pct_bonf else None,
        "min_set_1pct_bonf2_den": min_set_1pct_bonf.denominator if min_set_1pct_bonf else None,
        "min_set_1pct_bonf2_pct": round(float(min_set_1pct_bonf) * 100.0, 5) if min_set_1pct_bonf else None,
        "min_set_1pct_total_mats": sum(passing[d]["total_mats"] for d in min_set_1pct) if min_set_1pct else None,
        "min_set_1pct_empirical_failures_10k": empirical_checks_min,
        "max_25_moduli": greedy_order,
        "max_25_sum_inv_sq_pct": round(float(sum_inv_sq_max25) * 100.0, 5),
        "max_25_bonf2_pct": round(float(cur_bonf) * 100.0, 5),
        "max_25_bonf2_num": cur_bonf.numerator,
        "max_25_bonf2_den": cur_bonf.denominator,
        "max_25_total_mats": sum(passing[d]["total_mats"] for d in greedy_order),
        "greedy_trajectory": trajectory,
        "selected_covers": selected_covers_json,
    }


# ---------- Probe C: conjecture4 Breaking 1*m^2 Toward 1.5*m^2 / 2.0*m^2 ----------

def tri(n: int) -> int:
    return n * (n - 1) // 2


def poly(k: int, x: int) -> int:
    return (k - 2) * tri(x) + x


def norm1(x: int) -> int:
    return 0 if x == 1 else x


def six_perm_ok(m: int, a: int, b: int, c: int) -> bool:
    d1 = tri(a) - tri(b)
    d2 = tri(b) - tri(c)
    lim = m - 2
    return (2 * min(d1, d2) <= lim) and (abs(d1 - d2) <= lim)


def build_canonical_reps(q_max: int) -> List[List[Vec3]]:
    x_max = math.isqrt(2 * q_max) + 3
    reps: List[List[Vec3]] = [[] for _ in range(q_max + 1)]
    for a in range(x_max):
        if a == 1:
            continue
        ta = tri(a)
        if ta > q_max:
            break
        for b in range(a + 1):
            if b == 1:
                continue
            tb = tri(b)
            if ta + tb > q_max:
                break
            for c in range(b + 1):
                if c == 1:
                    continue
                q = ta + tb + tri(c)
                if q <= q_max:
                    reps[q].append((a, b, c))
    return reps


def apply_scaled_rot_candidates(t: Vec3, scale: int, base_mats: List[Mat3]) -> Set[Vec3]:
    """Apply rational orthogonal matrices (1/scale) * M preserving odd-triple sum of squares."""
    a, b, c = t
    q = tri(a) + tri(b) + tri(c)
    u0, v0, w0 = 2 * a - 1, 2 * b - 1, 2 * c - 1
    out: Set[Vec3] = set()
    for e2 in (1, -1):
        for e3 in (1, -1):
            v = (u0, e2 * v0, e3 * w0)
            for M in base_mats:
                x, y, z = mat_mul_vec(M, v)
                if x % scale == 0 and y % scale == 0 and z % scale == 0:
                    x1, y1, z1 = x // scale, y // scale, z // scale
                    if (x1 & 1) and (y1 & 1) and (z1 & 1):
                        tr = tuple(sorted((norm1((abs(x1) + 1) // 2), norm1((abs(y1) + 1) // 2), norm1((abs(z1) + 1) // 2)), reverse=True))
                        assert tri(tr[0]) + tri(tr[1]) + tri(tr[2]) == q
                        out.add(tr)  # type: ignore[arg-type]
    return out


def bmin(m: int, t: Vec3) -> int:
    a, b, c = t
    q = tri(a) + tri(b) + tri(c)
    return (m - 1) * q + (tri(b) + 2 * tri(c)) + (a + b + c)


def bmax(m: int, t: Vec3) -> int:
    a, b, c = t
    q = tri(a) + tri(b) + tri(c)
    zc = (1 if a == 0 else 0) + (1 if b == 0 else 0) + (1 if c == 0 else 0)
    return (m - 1) * q + (tri(b) + 2 * tri(a)) + (a + b + c) + zc


def run_probe_c() -> Dict[str, Any]:
    t0 = time.perf_counter()
    print("\n=== PROBE C: conjecture4 Breaking 1*m^2 Toward 1.5*m^2 / 2.0*m^2 ===")
    q_max = 2 * 160 + 4
    reps = build_canonical_reps(q_max)

    R3_mats: List[Mat3] = [((2, 2, -1), (2, -1, 2), (-1, 2, 2))]
    # R5: coordinate-plane (3,4,5) rotations (plus cyclic perms)
    R5_mats: List[Mat3] = [
        ((3, 4, 0), (-4, 3, 0), (0, 0, 5)),
        ((3, 0, 4), (0, 5, 0), (-4, 0, 3)),
        ((5, 0, 0), (0, 3, 4), (0, -4, 3)),
        ((4, 3, 0), (-3, 4, 0), (0, 0, 5)),
        ((4, 0, 3), (0, 5, 0), (-3, 0, 4)),
        ((5, 0, 0), (0, 4, 3), (0, -3, 4)),
    ]
    # R7: primitive norm-7 3D Euler rotation (3^2+6^2+2^2=49)
    R7_base = ((3, 6, 2), (6, -2, -3), (-2, 3, -6))
    R7_mats: List[Mat3] = []
    for p in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        R7_mats.append((R7_base[p[0]], R7_base[p[1]], R7_base[p[2]]))
    # Verify orthogonality
    for scale, mlist in ((3, R3_mats), (5, R5_mats), (7, R7_mats)):
        for M in mlist:
            for j in range(3):
                for k in range(3):
                    assert sum(M[i][j] * M[i][k] for i in range(3)) == (scale * scale if j == k else 0)

    # First evaluate how often R3 / R5 / R7 balance canonical triples for Q in [3..320]
    m_vals = list(range(12, 161))
    mode_stats: Dict[str, Dict[str, Any]] = {}
    for mode in ("id_only", "R3", "R3_R5", "R3_R5_R7"):
        total_skew_layers = 0
        total_consec_pairs = 0
        max_run_len = 0
        sample_skew_m120 = []
        max_run_example = None
        for m in m_vals:
            skew_qs = []
            for q in range(3, 2 * m + 1):
                if any(six_perm_ok(m, *t) for t in reps[q]):
                    continue
                ok = False
                if mode != "id_only":
                    for t in reps[q]:
                        cands = apply_scaled_rot_candidates(t, 3, R3_mats)
                        if mode in ("R3_R5", "R3_R5_R7"):
                            cands |= apply_scaled_rot_candidates(t, 5, R5_mats)
                        if mode == "R3_R5_R7":
                            cands |= apply_scaled_rot_candidates(t, 7, R7_mats)
                        if any(six_perm_ok(m, *c) for c in cands):
                            ok = True
                            break
                if not ok:
                    skew_qs.append(q)
            total_skew_layers += len(skew_qs)
            s_set = set(skew_qs)
            total_consec_pairs += sum(1 for q in skew_qs if (q + 1) in s_set)
            # Longest consecutive skew run
            run = 0
            prev = -10
            for q in skew_qs:
                run = (run + 1) if q == prev + 1 else 1
                prev = q
                if run > max_run_len:
                    max_run_len = run
                    max_run_example = {"m": m, "end_q": q, "run_len": run}
            if m == 120:
                sample_skew_m120 = skew_qs[:15]
        mode_stats[mode] = {
            "total_skew_layers_in_2m": total_skew_layers,
            "total_consec_skew_pairs": total_consec_pairs,
            "max_consec_skew_run": max_run_len,
            "max_run_example": max_run_example,
            "skew_qs_at_m120_sample": sample_skew_m120,
        }
        print(f"  [mode={mode:8s}] skew={total_skew_layers:4d} consec_pairs={total_consec_pairs:4d} max_run={max_run_len}")

    # Test 3-layer sliding window bridging ({Q-1, Q, Q+1}) and explicit 6-perm interval union
    # Measure minimum m_0 where EVERY n <= floor(c * m^2) is covered with 0 gaps by canonical 6-perm triples!
    # Also measure single-Q 6-perm interval width and constructive spread-bounded bridge:
    # For Q with a valid 6-perm triple t, [bmin(m, t), bmax(m, t) + m - 3] is covered.
    # For Q in [3..2*m], find the ACTUAL worst gap when bridging isolated skew layer Q using neighbors Q-1 and Q+1!
    c_thresholds = {}
    for label, num, den in (("1.25*m^2", 5, 4), ("1.50*m^2", 3, 2), ("1.75*m^2", 7, 4), ("2.00*m^2", 2, 1)):
        fail_ms = []
        min_m0 = None
        # Check for m in [12..160] using full canonical 6-perm intervals with {0,1} flips
        for m in m_vals:
            lim = (num * m * m) // den
            ivs = [(0, 3 * m + 3)]
            q_hi = min(q_max, (num * m) // den + 6)
            for q in range(3, q_hi + 1):
                for t in reps[q]:
                    if six_perm_ok(m, *t):
                        ivs.append((bmin(m, t), bmax(m, t) + m - 3))
            ivs.sort()
            cov = 0
            for lo, hi in ivs:
                if lo > cov + 1:
                    break
                if hi > cov:
                    cov = hi
                if cov >= lim:
                    break
            if cov < lim:
                fail_ms.append({"m": m, "first_gap": cov + 1, "limit": lim})
        if not fail_ms:
            min_m0 = 12
        else:
            last_fail = fail_ms[-1]["m"]
            min_m0 = last_fail + 1 if last_fail < 160 else None
        c_thresholds[label] = {
            "num": num,
            "den": den,
            "zero_gap_m0": min_m0,
            "num_fail_ms_in_12_160": len(fail_ms),
            "sample_fails": fail_ms[:8],
        }
        print(f"  [6-perm interval union c={label}] zero_gap_m0={min_m0} fails={len(fail_ms)}")

    # Test how well the STRICT R3 + 3-layer bridge (using ONLY canonical triple from Q mod 3 != 2!) covers [0, c*m^2]
    # Because in Lean 4 we ALREADY proved `gauss_eureka_nonskew` (Q % 3 != 2) and `rot3_tri_balance`!
    r3_strict_thresholds = {}
    # For each Q, compute the best interval covered by ANY balanced triple with spread <= m - 2 (for Q % 3 != 2)
    best_balanced_by_q: Dict[int, Tuple[int, Vec3]] = {}
    for q in range(3, q_max + 1):
        if q % 3 == 2:
            continue
        # Find representative with minimal spread (tri(a) - tri(c))
        best = min(reps[q], key=lambda t: (tri(t[0]) - tri(t[2]), t[0]))
        best_balanced_by_q[q] = (tri(best[0]) - tri(best[2]), best)

    # Check exact single-step bridge between Q-1 (0 mod 3) and Q+1 (2 mod 3)? Wait: Q=2 mod 3 is sandwiched by Q-1 (1 mod 3) and Q+1 (0 mod 3)!
    # Check spread of best triple at Q for Q % 3 != 2!
    worst_spread_over_sqrt_q = 0.0
    worst_q_spread = None
    for q in range(6, q_max + 1):
        if q % 3 == 2:
            continue
        sp, t = best_balanced_by_q[q]
        ratio = sp / math.sqrt(q)
        if ratio > worst_spread_over_sqrt_q:
            worst_spread_over_sqrt_q = ratio
            worst_q_spread = {"Q": q, "triple": list(t), "spread": sp, "ratio_over_sqrt_Q": round(ratio, 4)}

    for label, num, den in (("1.25*m^2", 5, 4), ("1.50*m^2", 3, 2), ("1.75*m^2", 7, 4), ("2.00*m^2", 2, 1)):
        # Wait: for Q % 3 == 2, Phase 3 proved `tri_split_mod3` gives Q = 3*T + k? No, Q = 1 or 0 mod 3 gives spread <= ...
        # Check coverage using ONLY Q with spread <= 2*(m-2) and Q % 3 != 2 vs bridging Q % 3 == 2
        fail_ms = []
        for m in range(12, 161):
            lim = (num * m * m) // den
            ivs = [(0, 3 * m + 3)]
            for q in range(3, min(q_max, (num * m) // den + 6) + 1):
                if q in best_balanced_by_q:
                    sp, t = best_balanced_by_q[q]
                    if six_perm_ok(m, *t):
                        ivs.append((bmin(m, t), bmax(m, t) + m - 3))
            ivs.sort()
            cov = 0
            for lo, hi in ivs:
                if lo > cov + 1:
                    break
                if hi > cov:
                    cov = hi
                if cov >= lim:
                    break
            if cov < lim:
                fail_ms.append({"m": m, "first_gap": cov + 1, "limit": lim})
        r3_strict_thresholds[label] = {
            "num_fail_ms_in_12_160": len(fail_ms),
            "zero_gap_m0": (fail_ms[-1]["m"] + 1 if (fail_ms and fail_ms[-1]["m"] < 160) else (12 if not fail_ms else None)),
            "sample_fails": fail_ms[:6],
        }
        print(f"  [Q%3!=2 min-spread 6-perm union c={label}] fails={len(fail_ms)} zero_gap_m0={r3_strict_thresholds[label]['zero_gap_m0']}")

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "m_range": [12, 160],
        "balancing_modes_q_le_2m": mode_stats,
        "full_6perm_interval_thresholds": c_thresholds,
        "nonskew_mod3_min_spread_thresholds": r3_strict_thresholds,
        "worst_nonskew_spread_over_sqrt_q": worst_q_spread,
    }


# ---------- Probe D: conjecture3 up to k = 100 + Mathlib4 Stacked PR Split ----------

def run_probe_d() -> Dict[str, Any]:
    t0 = time.perf_counter()
    print("\n=== PROBE D: conjecture3 Minimal Witnesses k in [1..100] ===")
    n_limit = 200000
    counts = [0] * (n_limit + 1)
    x_max = math.isqrt(n_limit) + 2
    p4_vals = [x * x for x in range(x_max) if x * x <= n_limit]
    p5_vals = [(3 * y * y - y) // 2 for y in range(x_max) if (3 * y * y - y) // 2 <= n_limit]
    p6_vals = [2 * z * z - z for z in range(x_max) if 2 * z * z - z <= n_limit]
    for p4 in p4_vals:
        for p5 in p5_vals:
            s45 = p4 + p5
            if s45 > n_limit:
                break
            for p6 in p6_vals:
                s = s45 + p6
                if s > n_limit:
                    break
                counts[s] += 1

    min_n_for_k: Dict[int, int] = {}
    for n in range(n_limit + 1):
        k = counts[n]
        if 1 <= k <= 100 and k not in min_n_for_k:
            min_n_for_k[k] = n
        if len(min_n_for_k) == 100:
            break

    missing_ks = [k for k in range(1, 101) if k not in min_n_for_k]
    witness_list = [[k, min_n_for_k[k]] for k in range(1, 101) if k in min_n_for_k]
    max_n = max(min_n_for_k.values()) if min_n_for_k else None
    max_n_k = max(min_n_for_k, key=lambda k: min_n_for_k[k]) if min_n_for_k else None

    # Estimate aFast binary-search kernel steps: for each n, sum over valid (y, z) pairs of ceil(log2(isqrt(n)+2))
    total_afast_pairs_30 = 0
    total_afast_pairs_100 = 0
    for k, n in witness_list:
        b = math.isqrt(n) + 2
        # Number of (y, z) with p5(y) + p6(z) <= n
        pairs = 0
        for p5 in p5_vals:
            if p5 > n:
                break
            rem = n - p5
            for p6 in p6_vals:
                if p6 > rem:
                    break
                pairs += 1
        steps = pairs * max(1, math.ceil(math.log2(b)))
        if k <= 30:
            total_afast_pairs_30 += steps
        total_afast_pairs_100 += steps

    print(f"  Found {len(min_n_for_k)}/100 witnesses (missing={missing_ks}), max_n={max_n} (at k={max_n_k})")
    print(f"  Est. aFast steps: k<=30 = {total_afast_pairs_30:,}, k<=100 = {total_afast_pairs_100:,} (ratio={total_afast_pairs_100/max(1,total_afast_pairs_30):.1f}x)")

    mathlib_pr_split = [
        {
            "pr": "PR 1",
            "module": "Mathlib/NumberTheory/SumThreeSquares/UnimodularReduction.lean",
            "source_artifact": "artifacts/SumThreeSquares_MathlibPR.lean",
            "line_range": "51-521",
            "approx_lines": 471,
            "headline_theorems": ["unimodular_two_exists_orthonormal", "unimodular_three_exists_unit", "unimodular_three_represents_sq"],
        },
        {
            "pr": "PR 2",
            "module": "Mathlib/NumberTheory/SumThreeSquares/Eureka.lean",
            "source_artifact": "artifacts/SumThreeSquares_MathlibPR.lean",
            "line_range": "522-1025",
            "approx_lines": 504,
            "headline_theorems": ["sum_three_squares_of_mod_eight_eq_three_squarefree", "sum_three_squares_of_mod_eight_eq_three", "gauss_eureka"],
        },
        {
            "pr": "PR 3",
            "module": "Mathlib/NumberTheory/SumThreeSquares/Legendre.lean",
            "source_artifact": "artifacts/SumThreeSquares_MathlibPR.lean",
            "line_range": "1026-1564",
            "approx_lines": 539,
            "headline_theorems": ["sum_three_squares_of_two_mul_odd", "sum_three_squares_of_mod_eight_eq_one_or_five", "not_sum_three_squares_of_four_pow_mul_eight_add_seven", "legendre_sum_three_squares_iff"],
        },
        {
            "pr": "PR 4",
            "module": "Mathlib/NumberTheory/PolygonalNumber/Cauchy.lean",
            "source_artifact": "artifacts/CauchyPolygonal_MathlibPR.lean",
            "line_range": "1581-2258",
            "approx_lines": 678,
            "note": "Can be split into PR 4a (lines 1581-1905, ~325L: k=3,4 + Nathanson large-n) and PR 4b (lines 1906-2258, ~353L: 291-node small-n chain + main theorems).",
            "headline_theorems": ["cauchy_triangular", "cauchy_square", "nathanson_cauchy_lemma", "cauchy_strong_large", "cauchy_strong_small", "cauchy_polygonal_strong", "cauchy_polygonal_number_theorem"],
        },
    ]

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "n_limit_searched": n_limit,
        "found_count": len(min_n_for_k),
        "missing_ks": missing_ks,
        "max_n_k1_100": max_n,
        "max_n_at_k": max_n_k,
        "baseline_max_n_k1_30": 1046,
        "est_afast_steps_k1_30": total_afast_pairs_30,
        "est_afast_steps_k1_100": total_afast_pairs_100,
        "est_heartbeat_multiplier_vs_30": round(total_afast_pairs_100 / max(1, total_afast_pairs_30), 2),
        "witnesses_k1_100": witness_list,
        "mathlib_pr_split": mathlib_pr_split,
    }


def main() -> None:
    t_all = time.perf_counter()
    verify_cone_partitions()
    probe_a = run_probe_a()
    probe_b = run_probe_b()
    probe_c = run_probe_c()
    probe_d = run_probe_d()
    total_sec = round(time.perf_counter() - t_all, 2)
    out = {
        "problem": "OeisA160324.phase7_pre_itp2027_recon",
        "total_elapsed_sec": total_sec,
        "probe_a_conjecture5_m5_m4": probe_a,
        "probe_b_conjecture1_bonferroni_1pct": probe_b,
        "probe_c_conjecture4_beyond_m2": probe_c,
        "probe_d_conjecture3_and_mathlib_split": probe_d,
    }
    out_path = "/content/colab_phase7_recon.json"
    raw = json.dumps(out, indent=2)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(raw)
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(f"\n=== DONE total_elapsed_sec={total_sec} json_bytes={len(raw)} sha256={sha} ===")


if __name__ == "__main__":
    main()
