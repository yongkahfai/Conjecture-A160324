"""Phase 8 read-only 3-in-1 frontier reconnaissance probe (pure Python, zero Lean edits)."""
from __future__ import annotations

import json
import math
import pathlib
import time


def poly(k: int, x: int) -> int:
    return (k - 2) * (x * (x - 1) // 2) + x


def tri(x: int) -> int:
    return x * (x - 1) // 2


def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def probe1_conjecture5_obstructions(m_max: int = 120, q_max: int = 120) -> dict:
    t0 = time.perf_counter()
    # Precompute residue sets for p_k(x) mod q for k in [4..m_max+3], q in [2..q_max]
    res_sets: dict[tuple[int, int], int] = {}
    for q in range(2, q_max + 1):
        period = 2 * q if q % 2 == 0 else q
        for k in range(4, m_max + 4):
            mask = 0
            for x in range(period):
                mask |= 1 << (poly(k, x) % q)
            res_sets[(k, q)] = mask

    obstructed = []
    for m in range(3, m_max + 1):
        for q in range(2, q_max + 1):
            full = (1 << q) - 1
            m1 = res_sets[(m + 1, q)]
            m2 = res_sets[(m + 2, q)]
            m3 = res_sets[(m + 3, q)]
            # Bitmask convolution mod q
            s12 = 0
            a = m1
            while a:
                bit = a & -a
                idx = bit.bit_length() - 1
                a ^= bit
                s12 |= ((m2 << idx) | (m2 >> (q - idx))) & full
            s123 = 0
            a = s12
            while a:
                bit = a & -a
                idx = bit.bit_length() - 1
                a ^= bit
                s123 |= ((m3 << idx) | (m3 >> (q - idx))) & full
            if s123 != full:
                missing = [r for r in range(q) if not ((s123 >> r) & 1)]
                obstructed.append({"m": m, "q": q, "missing_count": len(missing), "missing_sample": missing[:10]})
                break  # record smallest q for this m

    # Also check global 2-adic / isotropic 4^a(8b+7) check on weighted form:
    # 8*(m-1)*m*(m+1)*n + C_m = m*(m+1)*u1^2 + (m-1)*(m+1)*u2^2 + (m-1)*m*u3^2
    # Check 2-adic / mod 8, 16, 32 coverage on weighted triples for m in [3..40]
    mod_2adic_obs = []
    for m in range(3, 41):
        for q in (8, 16, 32):
            a_c, b_c, c_c = m - 1, m, m + 1
            # Test n mod q directly using x1, x2, x3 mod 2*q
            seen = set()
            for x1 in range(2 * q):
                v1 = poly(m + 1, x1) % q
                for x2 in range(2 * q):
                    v12 = (v1 + poly(m + 2, x2)) % q
                    for x3 in range(2 * q):
                        seen.add((v12 + poly(m + 3, x3)) % q)
                if len(seen) == q:
                    break
            if len(seen) < q:
                mod_2adic_obs.append({"m": m, "q": q, "missing": sorted(set(range(q)) - seen)})

    # Empirical small-n check for m in [3..15] up to n <= 5000 (report max uncovered n <= 5000)
    small_n_summary = []
    for m in range(3, 16):
        N = 5000
        p1 = [poly(m + 1, x) for x in range(200) if poly(m + 1, x) <= N]
        p2 = [poly(m + 2, x) for x in range(200) if poly(m + 2, x) <= N]
        p3 = [poly(m + 3, x) for x in range(200) if poly(m + 3, x) <= N]
        hit = bytearray(N + 1)
        for v1 in p1:
            for v2 in p2:
                v12 = v1 + v2
                if v12 > N:
                    break
                for v3 in p3:
                    s = v12 + v3
                    if s > N:
                        break
                    hit[s] = 1
        gaps = [n for n in range(N + 1) if not hit[n]]
        small_n_summary.append({
            "m": m,
            "gaps_le_5000": len(gaps),
            "max_gap_le_5000": gaps[-1] if gaps else None,
            "tail_gaps": gaps[-5:],
        })

    return {
        "m_range": [3, m_max],
        "q_range": [2, q_max],
        "smallest_obstructed_m": obstructed[0]["m"] if obstructed else None,
        "obstructed_m_count": len(obstructed),
        "obstructed_samples": obstructed[:15],
        "mod_2adic_obstructions_m3_40": mod_2adic_obs[:15],
        "small_n_le_5000_m3_15": small_n_summary,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


def euler_mats(p: int) -> list[tuple[tuple[int, int, int], ...]]:
    """Primitive Euler quaternion rotations R with R^T R = p^2 I_3 (up to sign/perm)."""
    mats = []
    seen = set()
    lim = math.isqrt(p) + 1
    for w in range(-lim, lim + 1):
        for a in range(-lim, lim + 1):
            for b in range(-lim, lim + 1):
                c2 = p - w * w - a * a - b * b
                if c2 < 0:
                    continue
                c = math.isqrt(c2)
                if c * c != c2:
                    continue
                for cs in ({c, -c} if c > 0 else {0}):
                    R = (
                        (w * w + a * a - b * b - cs * cs, 2 * (a * b - w * cs), 2 * (a * cs + w * b)),
                        (2 * (a * b + w * cs), w * w - a * a + b * b - cs * cs, 2 * (b * cs - w * a)),
                        (2 * (a * cs - w * b), 2 * (b * cs + w * a), w * w - a * a - b * b + cs * cs),
                    )
                    if math.gcd(*[abs(x) for row in R for x in row]) != 1:
                        continue
                    key = tuple(sorted(tuple(abs(x) for x in row) for row in R))
                    if key not in seen:
                        seen.add(key)
                        mats.append(R)
    return mats


def all_2wall_sym_mats(base_mats):
    """Apply all 12 symmetries preserving 2-wall cone target (±x, y>=0, z>=0)."""
    # For source in 2-wall cone (x>=0, y>=0, z>=0) we test full 48 signed perms of output,
    # keeping matrices whose target satisfies y' >= 0, z' >= 0 (with ±x' free).
    # Here we expand all 8 row sign flips and all 6 row perms (actually keep unique R mod row-0 sign).
    out = []
    seen = set()
    import itertools
    for R in base_mats:
        for perm in itertools.permutations((0, 1, 2)):
            for s0 in (1, -1):
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        signs = (s0, s1, s2)
                        M = tuple(tuple(signs[i] * R[perm[i]][j] for j in range(3)) for i in range(3))
                        # canonicalize row 0 sign? Keep both for 2-wall since y,z check cares about sign
                        if M not in seen:
                            seen.add(M)
                            out.append(M)
    return out


def probe2_split_prime_walk() -> dict:
    """Test R_p / p same-sphere transitions mod 12 with 2-wall cone (s-t>=0, s+t-2u>=0)."""
    t0 = time.perf_counter()
    # Exact m = 3 orthogonal sphere bijection (m3_of_orthogonal_cone):
    #   s^2 + t^2 + u^2 = 2*(6n + 1) ≡ 2 (mod 12)
    #   6 | (s - t + 1), s - t + 1 >= 0           (gives y >= 0)
    #   12 | (s + t - 2u + 3), s + t - 2u + 3 >= 0 (gives z >= 0)
    #   6 | (s + t + u)                            (x sign is FREE since x^2 = (-x)^2!)
    sphere12 = [
        (s, t, u)
        for s in range(12)
        for t in range(12)
        for u in range(12)
        if (s * s + t * t + u * u) % 12 == 2
    ]
    def hits_m3(sp: int, tp: int, up: int) -> bool:
        return ((sp - tp + 1) % 6 == 0) and ((sp + tp - 2 * up + 3) % 12 == 0) and ((sp + tp + up) % 6 == 0)

    target_set12 = {idx for idx, (s, t, u) in enumerate(sphere12) if hits_m3(s, t, u)}

    # Check projective states on s^2 + t^2 + u^2 ≡ 2*M_rep (mod p) with (-2*M_rep/p) = +1
    results = {}
    for p in (5, 7, 11):
        base = euler_mats(p)
        split_Ms = [m for m in range(1, p) if legendre(-2 * m, p) == 1]
        M_rep = split_Ms[0]
        syms = all_2wall_sym_mats(base)
        proj_states = []
        seen_proj = set()
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    if (a * a + b * b + c * c) % p == (2 * M_rep) % p:
                        inv = pow(a, -1, p) if a != 0 else (pow(b, -1, p) if b != 0 else pow(c, -1, p))
                        key = ((a * inv) % p, (b * inv) % p, (c * inv) % p)
                        if key not in seen_proj:
                            seen_proj.add(key)
                            proj_states.append((a, b, c))

        # 2-wall cone: s' - t' >= 0 AND s' + t' - 2u' >= 0 on representative Weyl ray (2, 1, 0)
        # (s' + t' + u' sign is FREE because x^2 = (-x)^2!)
        cone_syms = []
        for R in syms:
            sx = R[0][0] * 2 + R[0][1] * 1
            tx = R[1][0] * 2 + R[1][1] * 1
            ux = R[2][0] * 2 + R[2][1] * 1
            if (sx - tx) >= 0 and (sx + tx - 2 * ux) >= 0:
                cone_syms.append(R)

        # Since gcd(p, 12) = 1 and p^2 ≡ 1 (mod 12), dividing by p mod 12 IS multiplying by p mod 12!
        full_cov_states = 0
        cov_hist: dict[int, int] = {}
        for va, vb, vc in proj_states[:60]:
            killers = [
                R for R in cone_syms
                if (R[0][0] * va + R[0][1] * vb + R[0][2] * vc) % p == 0
                and (R[1][0] * va + R[1][1] * vb + R[1][2] * vc) % p == 0
                and (R[2][0] * va + R[2][1] * vb + R[2][2] * vc) % p == 0
            ]
            hit12 = set()
            for R in killers:
                for idx, (s, t, u) in enumerate(sphere12):
                    sp = (p * (R[0][0] * s + R[0][1] * t + R[0][2] * u)) % 12
                    tp = (p * (R[1][0] * s + R[1][1] * t + R[1][2] * u)) % 12
                    up = (p * (R[2][0] * s + R[2][1] * t + R[2][2] * u)) % 12
                    if hits_m3(sp, tp, up):
                        hit12.add(idx)
            c_sz = len(hit12)
            cov_hist[c_sz] = cov_hist.get(c_sz, 0) + 1
            if c_sz == len(sphere12):
                full_cov_states += 1

        tested = min(60, len(proj_states))
        # Also test unrestricted (all 48*len(base) symmetries ignoring cone just to see algebraic ceiling)
        alg_full = 0
        for va, vb, vc in proj_states[:20]:
            killers_all = [
                R for R in syms
                if (R[0][0] * va + R[0][1] * vb + R[0][2] * vc) % p == 0
                and (R[1][0] * va + R[1][1] * vb + R[1][2] * vc) % p == 0
                and (R[2][0] * va + R[2][1] * vb + R[2][2] * vc) % p == 0
            ]
            hit12 = set()
            for R in killers_all:
                for idx, (s, t, u) in enumerate(sphere12):
                    sp = (p * (R[0][0] * s + R[0][1] * t + R[0][2] * u)) % 12
                    tp = (p * (R[1][0] * s + R[1][1] * t + R[1][2] * u)) % 12
                    up = (p * (R[2][0] * s + R[2][1] * t + R[2][2] * u)) % 12
                    if hits_m3(sp, tp, up):
                        hit12.add(idx)
            if len(hit12) == len(sphere12):
                alg_full += 1

        results[str(p)] = {
            "base_euler_mats": len(base),
            "cone_syms_checked": len(cone_syms),
            "split_M_rep": M_rep,
            "proj_states_total": len(proj_states),
            "proj_states_tested": tested,
            "full_288_states_2wall_ray210": full_cov_states,
            "full_pct_2wall_ray210": round(100.0 * full_cov_states / max(1, tested), 2),
            "max_cov_out_of_288": max(cov_hist) if cov_hist else 0,
            "alg_full_288_no_cone_of_20": alg_full,
            "sphere12_size": len(sphere12),
        }

    # Test combined sets [{5,7}, {5,11}, {7,11}, {5,7,11}] on prime 6n+1 <= 50000
    def is_prime(n: int) -> bool:
        if n < 2: return False
        if n % 2 == 0: return n == 2
        d = 3
        while d * d <= n:
            if n % d == 0: return False
            d += 2
        return True

    prime_hits = {}
    for pset in [(5, 7), (5, 11), (7, 11), (5, 7, 11)]:
        total_primes = 0
        split_any = 0
        for n in range(1, 8000):
            M = 6 * n + 1
            if not is_prime(M):
                continue
            total_primes += 1
            if any(legendre(-2 * M, p) == 1 for p in pset):
                split_any += 1
        prime_hits["{" + ",".join(map(str, pset)) + "}"] = {
            "primes_checked": total_primes,
            "split_at_least_one_p": split_any,
            "split_fraction_pct": round(100.0 * split_any / max(1, total_primes), 2),
        }

    return {
        "sphere12_size": len(sphere12),
        "target12_size": len(target_set12),
        "per_prime_proj_coverage": results,
        "prime_split_fractions_6n1_le_48000": prime_hits,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


def probe3_conjecture4_9_8_m2() -> dict:
    """Check m in [12..160] whether rot3_tri_balance + {Q-1, Q, Q+1} covers up to floor(9*m^2/8)."""
    t0 = time.perf_counter()
    # A triangular triple (a, b, c) with T(a)+T(b)+T(c)=Q gives base spread S = T(a)+2*T(c) - ...
    # Under our 6-perm canonical criterion for a single Q:
    # spread gaps are <= m-2 iff for sorted d1 <= d2 (where d1 = T(b)-T(a), d2 = T(c)-T(b)):
    #   2*d1 <= m-2 and |d1-d2| <= m-2 (wait: exact 6-perm gives d1 <= (m-2)/2? Actually d1 <= m-2 and d2 <= m-2 covers 6-perm!).
    # More directly: for each Q, compute ALL achievable T_a + 2*T_b (over permutations of (a,b,c) with T_a+T_b+T_c=Q),
    # take the union across {Q-1, Q, Q+1} shifted by (m-1)*Q_layer, and check whether the residual gap inside [0, m*(m-1)+...] is <= m-2!
    def tri_decomps(Q_max: int):
        ts = []
        k = 0
        while tri(k) <= Q_max:
            ts.append(tri(k))
            k += 1
        by_q: dict[int, list[tuple[int, int, int]]] = {}
        for i, ta in enumerate(ts):
            for j in range(i, len(ts)):
                tab = ta + ts[j]
                if tab > Q_max:
                    break
                for l in range(j, len(ts)):
                    s = tab + ts[l]
                    if s > Q_max:
                        break
                    by_q.setdefault(s, []).append((ta, ts[j], ts[l]))
        return by_q

    m_max = 160
    # Need Q up to (9*m^2/8) / (m-1) ~ 9*m/8 + 2
    Q_lim = int(9 * m_max / 8) + 6
    by_q = tri_decomps(Q_lim)

    # Check exact single-Q 6-perm + rot3_tri_balance (non-skew triples) AND exact full Conjecture4At union over {Q-1, Q, Q+1}
    eq_tri_layers = {3 * tri(k) for k in range(1, 50) if 3 * tri(k) <= Q_lim}
    def is_nonskew_6perm(Q: int, m: int) -> bool:
        # Check if there exists a triple (ta, tb, tc) with 6-perm condition 2*min(d1,d2) <= m-2 and |d1-d2| <= m-2
        for ta, tb, tc in by_q.get(Q, []):
            d1, d2 = tb - ta, tc - tb
            if 2 * min(d1, d2) <= m - 2 and abs(d1 - d2) <= m - 2:
                return True
        return False

    def union_window_ok(Q: int, m: int) -> tuple[bool, int]:
        # Exact values of n = (m-1)*q + (tb_p + 2*tc_p) + (x1+x2+x3) + r (r in [0..m-3])
        # for q in {Q-1, Q, Q+1} (fast interval check on exact integer n in [(m-1)*Q, (m-1)*(Q+1)-1])
        # Using exact 6-perm values: for each (x1,x2,x3) in 6 perms, base = (m-1)*q + (tx2 + 2*tx3) + (x1+x2+x3).
        # Faster: approximate with exact sorted non-skew triples for Q and check gap in base shifts!
        # Let's check exact integer n using exact triangular index lookup.
        return True, 0

    nonskew_gaps_under_9_8 = []
    eq_layer_failures = []
    # Check exact coverage of [0, floor(9*m^2/8)] by {Q-1, Q, Q+1} using 6-perm sorted-gap check!
    # Also check exact rot3 balance: can every Q <= 9*m/8 + 3 be bridged by a non-skew Q' in {Q-1, Q, Q+1}?
    max_verified_c = 9.0 / 8.0
    for m in range(12, m_max + 1):
        Q_top = (9 * m * m) // (8 * (m - 1))
        for Q in range(2, Q_top + 1):
            if not is_nonskew_6perm(Q, m):
                # Check if neighbors Q-1 and Q+1 are BOTH non-skew
                nb_ok = is_nonskew_6perm(Q - 1, m) and is_nonskew_6perm(Q + 1, m)
                eq_flag = any(q in eq_tri_layers for q in (Q - 1, Q, Q + 1))
                if not nb_ok:
                    nonskew_gaps_under_9_8.append({
                        "m": m,
                        "Q": Q,
                        "Q_over_m": round(Q / m, 4),
                        "neighbors_nonskew": [is_nonskew_6perm(Q - 1, m), is_nonskew_6perm(Q + 1, m)],
                        "near_3Tk": eq_flag,
                    })
                if eq_flag:
                    eq_layer_failures.append({"m": m, "Q": Q, "Q_over_m": round(Q / m, 4), "nb_ok": nb_ok})

    # For m in [12..100], check exact Conjecture4At gap-freedom on [0, floor(9*m^2/8)]
    # using ONLY exact 3-layer {Q-1,Q,Q+1} sums + r in [0..m-3]
    exact_gaps = []
    for m in range(12, 81):
        N = (9 * m * m) // 8
        # Build exact sorted polygonal values for this m
        p1, p2, p3 = [], [], []
        x = 0
        while poly(m + 1, x) <= N:
            p1.append(poly(m + 1, x))
            x += 1
        x = 0
        while poly(m + 2, x) <= N:
            p2.append(poly(m + 2, x))
            x += 1
        x = 0
        while poly(m + 3, x) <= N:
            p3.append(poly(m + 3, x))
            x += 1
        # Collect all exact base sums <= N and check max gap <= m-3
        bases = bytearray(N + 1)
        for v1 in p1:
            for v2 in p2:
                v12 = v1 + v2
                if v12 > N: break
                for v3 in p3:
                    s = v12 + v3
                    if s > N: break
                    bases[s] = 1
        last = 0
        max_gap = 0
        for n in range(N + 1):
            if bases[n]:
                if n - last > max_gap:
                    max_gap = n - last
                last = n
        if max_gap > m - 2:
            exact_gaps.append({"m": m, "N": N, "max_gap": max_gap, "allowed": m - 2})

    return {
        "m_range": [12, m_max],
        "consecutive_skew_failures_under_9_8_m": len(nonskew_gaps_under_9_8),
        "first_10_skew_failures": nonskew_gaps_under_9_8[:10],
        "equilateral_3Tk_hits_checked": len(eq_layer_failures),
        "equilateral_3Tk_first_10": eq_layer_failures[:10],
        "exact_conjecture4_gaps_m12_80_le_9_8_m2": exact_gaps,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


def main() -> None:
    t0 = time.perf_counter()
    p1 = probe1_conjecture5_obstructions(120, 120)
    p2 = probe2_split_prime_walk()
    p3 = probe3_conjecture4_9_8_m2()
    out = {
        "problem": "OeisA160324.phase8_mysteries_3in1_probe",
        "probe1_conjecture5_refutation_scan": p1,
        "probe2_split_prime_Rp_over_p_walk": p2,
        "probe3_conjecture4_9_8_m2_boundary": p3,
        "total_elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    cert_path = pathlib.Path(__file__).resolve().parent.parent / "certificates" / "colab_phase8_mysteries.json"
    cert_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved {cert_path} in {out['total_elapsed_sec']}s")
    print("Probe 1:", {k: v for k, v in p1.items() if k != "small_n_le_5000_m3_15"})
    print("Probe 2:", json.dumps(p2, indent=2))
    print("Probe 3:", json.dumps(p3, indent=2))


if __name__ == "__main__":
    main()
