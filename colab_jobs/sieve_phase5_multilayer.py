"""Phase 5 (v4.0) reconnaissance script for OEIS A160324.

Executed on Google Colab (colab-mcp) to produce certificates/colab_phase5_multilayer_recon.json:
  - Probe 1:
      (1a) Skew-only failure set B(m) under the exact 6-permutation criterion across m in [3..120],
           Q in [3..3*m], consecutive skew pairs, and test of neighbor bridge inequality
           Bmin_m(Q+1) <= Bmax_m(Q-1) + (m - 2).
      (1b) Universal R_3 orthogonal balancing on Q = 0, 1 (mod 3) plus fixed-a Gap-2 bridges
           and full multi-layer canonical union coverage past m*(m+2) toward 1.5*m^2 / 2*m^2.
      (1c) Sharpened conjecture2 cubic (m^3/2, m^3) and degree-doubling tower
           4*m*(m/8)^(2^t) invariants for t in [0..5], m in [12..256].
  - Probe 2:
      Greedy set-cover over odd moduli coprime to 6:
        composites: {55, 65, 77, 85, 91, 95, 115, 119}
        small high-yield: {25, 29, 31, 37, 41, 43, 53}
      testing 0-split, 2-way, and 4-way unimodular Weyl splits (<= 25 matrices per sub-cone),
      maximizing exact rational inclusion-exclusion union density with existing {49, 35}
      (target > 0.25%, ideally 0.30%-0.45%), and empirically testing k in [0..10,000].
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import json
import math
import time
from typing import Any, Dict, List, Optional, Set, Tuple


def tri(n: int) -> int:
    return n * (n - 1) // 2


def poly(k: int, x: int) -> int:
    return (k - 2) * tri(x) + x


def is_canonical(a: int, b: int, c: int) -> bool:
    return a >= b >= c >= 0 and a != 1 and b != 1 and c != 1


def norm1(x: int) -> int:
    return 0 if x == 1 else x


def zcount(a: int, b: int, c: int) -> int:
    return (1 if a == 0 else 0) + (1 if b == 0 else 0) + (1 if c == 0 else 0)


def bmin(m: int, a: int, b: int, c: int) -> int:
    q = tri(a) + tri(b) + tri(c)
    return (m - 1) * q + (tri(b) + 2 * tri(c)) + (a + b + c)


def bmax(m: int, a: int, b: int, c: int) -> int:
    q = tri(a) + tri(b) + tri(c)
    return (m - 1) * q + (tri(b) + 2 * tri(a)) + (a + b + c) + zcount(a, b, c)


def six_perm_ok(m: int, a: int, b: int, c: int) -> bool:
    d1 = tri(a) - tri(b)
    d2 = tri(b) - tri(c)
    lim = m - 2
    return (2 * min(d1, d2) <= lim) and (abs(d1 - d2) <= lim)


def build_canonical_reps(q_max: int) -> List[List[Tuple[int, int, int]]]:
    x_max = math.isqrt(2 * q_max) + 3
    reps: List[List[Tuple[int, int, int]]] = [[] for _ in range(q_max + 1)]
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


def r3_balance_candidates(a: int, b: int, c: int) -> List[Tuple[int, int, int]]:
    """Apply R_3 = (1/3)[[2,2,-1],[2,-1,2],[-1,2,2]] on signed (2a-1, 2b-1, 2c-1)."""
    q = tri(a) + tri(b) + tri(c)
    u0, v0, w0 = 2 * a - 1, 2 * b - 1, 2 * c - 1
    out: Set[Tuple[int, int, int]] = set()
    for e2 in (1, -1):
        for e3 in (1, -1):
            v, w = e2 * v0, e3 * w0
            if (u0 + v + w) % 3 != 0:
                continue
            u1 = (2 * u0 + 2 * v - w) // 3
            v1 = (2 * u0 - v + 2 * w) // 3
            w1 = (-u0 + 2 * v + 2 * w) // 3
            assert u1 * u1 + v1 * v1 + w1 * w1 == 8 * q + 3
            assert (u1 % 2 == 1) and (v1 % 2 == 1) and (w1 % 2 == 1)
            triple = sorted(
                (norm1((abs(u1) + 1) // 2), norm1((abs(v1) + 1) // 2), norm1((abs(w1) + 1) // 2)),
                reverse=True,
            )
            a1, b1, c1 = triple
            assert tri(a1) + tri(b1) + tri(c1) == q
            assert is_canonical(a1, b1, c1)
            out.add((a1, b1, c1))
    return sorted(out)


def intervals_6perm_flips(m: int, a: int, b: int, c: int) -> List[Tuple[int, int]]:
    perms = {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    out: List[Tuple[int, int]] = []
    for x1, x2, x3 in perms:
        for u in ((0, 1) if x1 == 0 else (x1,)):
            for v in ((0, 1) if x2 == 0 else (x2,)):
                for w in ((0, 1) if x3 == 0 else (x3,)):
                    base = poly(m + 1, u) + poly(m + 2, v) + poly(m + 3, w)
                    out.append((base, base + m - 3))
    return out


def first_gap(ivs: List[Tuple[int, int]], limit: int) -> int:
    ivs.sort()
    cov = -1
    for lo, hi in ivs:
        if lo > cov + 1:
            return cov + 1
        if hi > cov:
            cov = hi
        if cov >= limit:
            return limit + 1
    return cov + 1


def run_probe_1() -> Dict[str, Any]:
    t_start = time.perf_counter()
    m_list = list(range(3, 121))
    q_max = 3 * 120 + 2
    reps = build_canonical_reps(q_max)

    # 1a: Skew-only failure set B(m) & neighbor bridge test
    skew_summary = []
    neighbor_fails_balanced = 0
    neighbor_fails_maxspread = 0
    consec_skew_instances = 0
    total_skew_layers_in_2m = 0

    # 1b: R_3 balancing & multi-layer thresholds
    r3_norm_violations = 0
    min_r3_ratio_over_m = 999.0
    min_r3_ratio_m_ge_12 = 999.0
    min_r3_detail = {}

    multi_union_min_ratio_m2 = 999.0
    multi_union_gaps_under_2m2 = []
    multi_union_gaps_under_15m2 = []
    r3_bridge_table = []

    # Check R_3 directly on all canonical triples up to Q = 360
    r3_non_2_no_6perm_samples = []

    # Helper to compute max spread after R_3 starting from worst (max-a) witness
    for m in m_list:
        q_lim = 3 * m
        b_set: List[int] = []
        best_6perm: Dict[int, Tuple[int, int, int]] = {}
        max_spread: Dict[int, Tuple[int, int, int]] = {}
        min_spread: Dict[int, Tuple[int, int, int]] = {}
        for q in range(3, q_lim + 1):
            rlist = reps[q]
            valid6 = [t for t in rlist if six_perm_ok(m, *t)]
            if valid6:
                best_6perm[q] = min(valid6, key=lambda t: tri(t[0]) - tri(t[2]))
            else:
                b_set.append(q)
            max_spread[q] = max(rlist, key=lambda t: (tri(t[0]) - tri(t[2]), t[0]))
            min_spread[q] = min(rlist, key=lambda t: (tri(t[0]) - tri(t[2]), -t[0]))

        # Consecutive skew pairs in [3..2*m]
        b_2m = [q for q in b_set if q <= 2 * m]
        total_skew_layers_in_2m += len(b_2m)
        b_2m_set = set(b_2m)
        consec_pairs = [(q, q + 1) for q in b_2m if (q + 1) in b_2m_set]
        consec_skew_instances += len(consec_pairs)

        # Test blueprint neighbor inequality Bmin_m(Q+1) <= Bmax_m(Q-1) + (m - 2)
        for q in b_2m:
            if (q - 1) in min_spread and (q + 1) in min_spread:
                bm_next = bmin(m, *min_spread[q + 1])
                bx_prev_min = bmax(m, *min_spread[q - 1])
                bx_prev_max = bmax(m, *max_spread[q - 1])
                if bm_next > bx_prev_min + (m - 2):
                    neighbor_fails_balanced += 1
                if bm_next > bx_prev_max + (m - 2):
                    neighbor_fails_maxspread += 1

        # 1b: R_3 threshold on Q % 3 != 2
        q_r3_ok = 2
        for q in range(3, q_lim + 1):
            if q % 3 == 2:
                q_r3_ok = q
                continue
            # Check if EVERY canonical triple at Q (or the worst max-a triple) maps to a 6-perm valid triple under R_3 or stays valid
            found_via_r3 = any(six_perm_ok(m, *t) for t in reps[q])
            if not found_via_r3:
                for t in reps[q]:
                    cands = r3_balance_candidates(*t)
                    if any(six_perm_ok(m, *c) for c in cands):
                        found_via_r3 = True
                        break
            if found_via_r3:
                q_r3_ok = q
            else:
                if m in (12, 20, 40, 80, 120) and len(r3_non_2_no_6perm_samples) < 10:
                    r3_non_2_no_6perm_samples.append({"m": m, "Q": q, "reps": [list(t) for t in reps[q][:5]]})
                break

        ratio_r3 = q_r3_ok / m
        if ratio_r3 < min_r3_ratio_over_m:
            min_r3_ratio_over_m = ratio_r3
            min_r3_detail = {"m": m, "q_r3_ok": q_r3_ok, "ratio": round(ratio_r3, 4)}
        if m >= 12 and ratio_r3 < min_r3_ratio_m_ge_12:
            min_r3_ratio_m_ge_12 = ratio_r3

        # Also check strict R_3 property: for a given max_q, every canonical triple (a,b,c) with Q%3!=2
        # has an R_3 image with spread <= 2*(m-2) and 6-perm valid
        # Full multi-layer canonical union coverage on selected m (and all m <= 60)
        if m <= 60 or m in (80, 100, 120):
            ivs_u = [(0, 3 * m + 3)]
            q_scan = min(q_lim, 2 * m + 4)
            for q in range(3, q_scan + 1):
                for t in reps[q]:
                    ivs_u.extend(intervals_6perm_flips(m, *t))
            lim_2m2 = 2 * m * m
            lim_15m2 = (3 * m * m) // 2
            g = first_gap(ivs_u, lim_2m2)
            if g <= lim_2m2:
                multi_union_gaps_under_2m2.append({"m": m, "first_gap": g, "limit": lim_2m2})
            if g <= lim_15m2:
                multi_union_gaps_under_15m2.append({"m": m, "first_gap": g, "limit": lim_15m2})
            multi_union_min_ratio_m2 = min(multi_union_min_ratio_m2, g / (m * m))

        if m in (4, 5, 6, 8, 10, 12, 15, 20, 25, 30, 40, 60, 80, 100, 120):
            # Test Gap-2 bridge on skew-only Q in [3..2*m]
            b_sample = b_2m[:10]
            skew_summary.append({
                "m": m,
                "num_skew_in_2m": len(b_2m),
                "first_skew_q": b_2m[0] if b_2m else None,
                "consec_skew_pairs_in_2m": consec_pairs[:5],
                "q_r3_ok": q_r3_ok,
                "q_r3_over_m": round(ratio_r3, 4),
                "sample_skew_qs": b_sample,
            })

            # Measure exact max Q covered contiguously starting from 0 using ONLY
            # (a) 6-perm valid triples + (b) Gap-2 neighbors on skew Q (full union of reps[Q-1..Q+1])
            q_max_bridge = min(q_lim, 2 * m + 4)
            ivs_br = [(0, 3 * m + 3)]
            for q in range(3, q_max_bridge + 1):
                for t in reps[q]:
                    ivs_br.extend(intervals_6perm_flips(m, *t))
            g_br = first_gap(ivs_br, (m - 1) * q_max_bridge)
            r3_bridge_table.append({
                "m": m,
                "first_gap_union": g_br,
                "ratio_over_m2": round(g_br / (m * m), 4),
            })

    # Verify R_3 strictly: for every Q in [3..360] with Q % 3 != 2, check if R_3 ALWAYS
    # produces a canonical triple with spread <= (2/3)*Q + 4 or check max spread ratio!
    r3_strict_max_spread_ratio = 0.0
    r3_strict_failures_mod01 = 0
    r3_checked_triples = 0
    r3_worst_example = None
    for q in range(3, 361):
        if q % 3 == 2:
            continue
        # Test on (a, 0, 0) or worst max-a triple
        for t in reps[q]:
            cands = r3_balance_candidates(*t)
            r3_checked_triples += 1
            if not cands:
                r3_strict_failures_mod01 += 1
                continue
            best = min(cands, key=lambda x: max(2 * min(tri(x[0]) - tri(x[1]), tri(x[1]) - tri(x[2])),
                                                abs((tri(x[0]) - tri(x[1])) - (tri(x[1]) - tri(x[2])))))
            d1 = tri(best[0]) - tri(best[1])
            d2 = tri(best[1]) - tri(best[2])
            gap = max(2 * min(d1, d2), abs(d1 - d2))
            if q >= 30:
                rat = gap / q
                if rat > r3_strict_max_spread_ratio:
                    r3_strict_max_spread_ratio = rat
                    r3_worst_example = {"Q": q, "src": list(t), "img": list(best), "gap": gap, "ratio": round(rat, 4)}

    # Check exact single-triple skew-only witness rate for Q = 0, 1, 2 (mod 3)
    # Specifically check fixed-a Gap-2 bridge feasibility for (a, b, c) with Q in [m+3..m+K]
    # Test K = 2..15 across all m in [5..120]: can EVERY Q <= m + K be covered unconditionally?
    uncond_k_check = {}
    for K in (2, 4, 6, 8, 10, 12, 16, 20):
        fails_K = []
        for m in range(5, 121):
            q_top = m + K
            # Single-Q full union of reps[q]
            ivs = [(0, 3 * m + 3)]
            for q in range(3, q_top + 1):
                for t in reps[q]:
                    ivs.extend(intervals_6perm_flips(m, *t))
            lim_n = m * (m + K)
            g = first_gap(ivs, lim_n)
            if g <= lim_n:
                fails_K.append({"m": m, "first_gap": g, "limit": lim_n})
        uncond_k_check[f"m_add_{K}"] = {
            "all_m_5_120_pass": len(fails_K) == 0,
            "num_failures": len(fails_K),
            "sample_failures": fails_K[:5],
        }

    # Test strict conjecture4_tight_interval (r <= m - 4) up to m*(m + K)
    def intervals_tight(m: int, a: int, b: int, c: int) -> List[Tuple[int, int]]:
        perms = {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
        out = []
        for x1, x2, x3 in perms:
            for u in ((0, 1) if x1 == 0 else (x1,)):
                for v in ((0, 1) if x2 == 0 else (x2,)):
                    for w in ((0, 1) if x3 == 0 else (x3,)):
                        base = poly(m + 1, u) + poly(m + 2, v) + poly(m + 3, w)
                        out.append((base, base + m - 4))
        return out

    tight_union_check = []
    for m in (12, 16, 20, 24, 30, 40, 60, 80, 100, 120):
        q_top = min(q_max, 2 * m)
        ivs_t = []
        for q in range(2, q_top + 1):
            for t in reps[q]:
                ivs_t.extend(intervals_tight(m, *t))
        ivs_t.sort()
        lo_target = 2 * m + 3
        hi_target = m * (m + 1)
        # Check coverage on [lo_target, (3*m*m)//2]
        cov = lo_target - 1
        for lo, hi in ivs_t:
            if hi < lo_target:
                continue
            if lo > cov + 1:
                break
            if hi > cov:
                cov = hi
        tight_union_check.append({
            "m": m,
            "tight_cov_from_2m3": cov,
            "ratio_over_m2": round(cov / (m * m), 4),
            "passes_m_mul_m": cov >= m * m,
            "passes_1p5_m2": cov >= (3 * m * m) // 2,
        })

    # 1c: conjecture2 sharpened invariants
    cubic_half_check = []
    for m in range(6, 65):
        # Using X = m - 4 on tight [2m+3, m*(m-1)] gives p_{m+4}(m-4) + m*(m-1)
        u_existing = poly(m + 4, m - 4) + m * (m - 1)
        # Using X = m - 2 on extended tight [2m+3, m*(m+1)] gives p_{m+4}(m-2) + m*(m+1)
        u_ext = poly(m + 4, m - 2) + m * (m + 1)
        cubic_half_check.append({
            "m": m,
            "existing_ge_m3_2": u_existing >= (m ** 3) // 2,
            "ext_ge_m3_2": u_ext >= (m ** 3) // 2,
            "existing_ratio": round(u_existing / (m ** 3), 4),
            "ext_ratio": round(u_ext / (m ** 3), 4),
        })
    min_m_cubic_half_existing = next((r["m"] for r in cubic_half_check if r["existing_ge_m3_2"]), None)
    min_m_cubic_half_ext = next((r["m"] for r in cubic_half_check if r["ext_ge_m3_2"]), None)

    # Check if ALL m >= min_m satisfy it
    all_existing_half = all(r["existing_ge_m3_2"] for r in cubic_half_check if r["m"] >= (min_m_cubic_half_existing or 999))
    all_ext_half = all(r["ext_ge_m3_2"] for r in cubic_half_check if r["m"] >= (min_m_cubic_half_ext or 999))

    # Check sharpened tower step invariant: base m/8, factor 4*m*(m/8)^(2^t)
    # Using step bound: (m + (3 + j) - 1) <= 9*m/8 for m >= 128 and t <= m/16
    tower_checks = []
    for t in range(0, 6):
        m = max(128, 16 * (4 * t + 10) ** 2)
        U0 = (m - 1) * (m - 2 - t)
        L_t = m * m // 4
        ok_base = (U0 - L_t) >= 4 * m * (m // 8)
        # Check inductive step for all j in 0..t-1:
        # gap >= 4*m*A, X = floor(8*(U-L_t)/(9*m)) >= floor(32*A/9)
        # Need p_{m+3+j+1}(X) >= 4*m*A^2
        # Check exact inequality with integer A = (m // 8)^(2^j)
        step_ok = True
        for j in range(t):
            # Symbolic check using minimum A = 1 for j=0 (actually A >= m//8 >= 16)
            A_min = (m // 8) ** (2 ** j)
            X_min = (32 * A_min) // 9
            # Actually compare against exact big int!
            lhs = 2 * poly(m + 3 + j + 1, X_min)
            rhs = 2 * (4 * m * (A_min ** 2))
            if lhs < rhs:
                step_ok = False
        tower_checks.append({
            "t": t,
            "m_min": m,
            "ok_base_4m_m8": ok_base,
            "ok_step_9_8": step_ok,
            "base_margin_ratio": round((U0 - L_t) / (4 * m * (m // 8)), 4),
            "height_log10": round(math.log10(4 * m) + (2 ** t) * math.log10(m // 8), 2),
        })

    # Also test tighter base m/4 with 2*m*(m/4)^(2^t) (or 1*m*(m/4)^(2^t))
    tower_m4_checks = []
    for t in range(0, 5):
        m = max(128, 16 * (4 * t + 10) ** 2)
        U0 = (m - 1) * (m - 2 - t)
        L_t = m * m // 4
        # Check c * m * (m // 4)^(2^t)
        for c in (2, 1):
            ok_b = (U0 - L_t) >= c * m * (m // 4)
            step_ok = True
            for j in range(t):
                A_min = (m // 4) ** (2 ** j)
                X_min = (8 * c * A_min) // 9
                if poly(m + 3 + j + 1, X_min) < c * m * (A_min ** 2):
                    step_ok = False
            if t == 0:
                tower_m4_checks.append({"t": t, "c": c, "m_min": m, "ok_base": ok_b, "ok_step": step_ok})
            elif c == 2:
                tower_m4_checks.append({"t": t, "c": c, "m_min": m, "ok_base": ok_b, "ok_step": step_ok})

    # Check exact c*m*(m/8)^(2^t) with 8*m/7 step or 9*m/8 step:
    # For X = floor(8*(U-L)/(9*m)), since U-L >= c*m*A, X >= (8*c/9)*A.
    # Then p_{m+3+j+1}(X) >= m * X*(X-1)/2 ~ m * (32*c^2/81) * A^2.
    # Need 32*c^2/81 >= c => c >= 81/32 = 2.53125! So c = 3 or c = 4 works!
    # Check c = 3 with base m/6, c = 4 with base m/8, c = 3 with base m/8:
    tower_c_summary = []
    for base_div, c in [(8, 4), (8, 3), (6, 3), (4, 3)]:
        all_ok = True
        for t in range(0, 5):
            m = max(128, 16 * (4 * t + 10) ** 2)
            U0 = (m - 1) * (m - 2 - t)
            L_t = m * m // 4
            if (U0 - L_t) < c * m * (m // base_div):
                all_ok = False
            for j in range(t):
                A_min = (m // base_div) ** (2 ** j)
                X_min = (8 * c * A_min) // 9
                if (m + 3 + j - 1) * (X_min - 1) + 1 > c * m * A_min:
                    all_ok = False
                if poly(m + 3 + j + 1, X_min) < c * m * (A_min ** 2):
                    all_ok = False
        tower_c_summary.append({"base_div": base_div, "c": c, "all_t_0_4_pass": all_ok})

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "m_range": [3, 120],
        "skew_and_neighbor_audit": {
            "total_skew_layers_in_2m": total_skew_layers_in_2m,
            "consec_skew_pairs_in_2m": consec_skew_instances,
            "neighbor_bridge_fails_balanced": neighbor_fails_balanced,
            "neighbor_bridge_fails_maxspread": neighbor_fails_maxspread,
        },
        "r3_balancing": {
            "checked_triples_q_3_360_mod01": r3_checked_triples,
            "strict_failures_mod01": r3_strict_failures_mod01,
            "max_spread_ratio_q_ge_30": round(r3_strict_max_spread_ratio, 4),
            "worst_r3_example": r3_worst_example,
            "min_r3_ok_over_m_all": round(min_r3_ratio_over_m, 4),
            "min_r3_ok_over_m_ge_12": round(min_r3_ratio_m_ge_12, 4),
            "min_r3_detail": min_r3_detail,
            "sample_non_mod2_no_6perm": r3_non_2_no_6perm_samples,
        },
        "multi_layer_union": {
            "min_ratio_over_m2": round(multi_union_min_ratio_m2, 4),
            "gaps_under_1p5_m2": multi_union_gaps_under_15m2[:10],
            "gaps_under_2_m2": multi_union_gaps_under_2m2[:10],
            "bridge_table": r3_bridge_table,
        },
        "unconditional_m_add_K_check": uncond_k_check,
        "tight_union_check": tight_union_check,
        "skew_summary_samples": skew_summary,
        "conjecture2_sharpening": {
            "min_m_cubic_half_existing": min_m_cubic_half_existing,
            "all_existing_half_pass": all_existing_half,
            "min_m_cubic_half_ext": min_m_cubic_half_ext,
            "all_ext_half_pass": all_ext_half,
            "cubic_samples": [r for r in cubic_half_check if r["m"] in (6, 8, 10, 12, 14, 15, 16, 18, 20, 30, 40)],
            "tower_4m_m8_checks": tower_checks,
            "tower_c_summary": tower_c_summary,
            "tower_m4_checks": tower_m4_checks,
        },
    }


# ---------- Probe 2: Greedy Set-Cover for conjecture1 Positive Density ----------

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
    """Generate distinct signed-permuted integer 3x3 similarity matrices R^T R = d^2 I_3
    from unit-scaled Euler quaternions of norm d."""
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


def greedy_cover_bitmask(
    good: List[Tuple[Tuple[int, ...], ...]],
    all_res: List[Tuple[int, int, int]],
    cap: int = 25,
) -> Optional[List[List[List[int]]]]:
    """Fast bitmask greedy set-cover over the 288 mod-12 residues."""
    full_mask = (1 << len(all_res)) - 1
    cov_items = []
    for R in good:
        mask = 0
        for idx, v in enumerate(all_res):
            if hits_congruence(R, v):
                mask |= 1 << idx
        if mask:
            cov_items.append((R, mask))
    # Deduplicate by mask keeping smallest entry norm
    by_mask: Dict[int, Tuple[Tuple[int, ...], ...]] = {}
    for R, mask in cov_items:
        if mask not in by_mask:
            by_mask[mask] = R
    items = list(by_mask.items())

    uncov = full_mask
    chosen: List[List[List[int]]] = []
    while uncov:
        if len(chosen) >= cap:
            return None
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
            return None
        chosen.append([list(row) for row in best_R])
        uncov &= ~best_mask
    return chosen


def exact_union_density(moduli: List[int]) -> Fraction:
    """Exact asymptotic density of union_d {6n+1 = 0 mod d^2} via CRT + inclusion-exclusion."""
    total = Fraction(0, 1)
    n = len(moduli)
    for r in range(1, n + 1):
        sign = 1 if (r % 2 == 1) else -1
        for combo in itertools.combinations(moduli, r):
            L = 1
            for d in combo:
                L = math.lcm(L, d)
            total += Fraction(sign, L * L)
    return total


def sphere_inverse(s: int, t: int, u: int) -> Tuple[int, int, int]:
    x = (s + t + u) // 6
    y = (s - t + 1) // 6
    z = (s + t - 2 * u + 3) // 12
    return (x, y, z)


def sum_three_squares_fast(target: int) -> Tuple[int, int, int]:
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


SPLIT_SPECS: Dict[str, List[List[Tuple[int, int, int]]]] = {
    "0split": [
        [(1, 0, 0), (1, 1, 0), (1, 1, 1)],
    ],
    "2split": [
        [(1, 0, 0), (2, 1, 0), (1, 1, 1)],
        [(2, 1, 0), (1, 1, 0), (1, 1, 1)],
    ],
    "4split": [
        [(1, 0, 0), (3, 1, 0), (1, 1, 1)],
        [(3, 1, 0), (2, 1, 0), (1, 1, 1)],
        [(2, 1, 0), (3, 2, 0), (1, 1, 1)],
        [(3, 2, 0), (1, 1, 0), (1, 1, 1)],
    ],
}


def pick_subcone_4split(s0: int, t0: int, u0: int) -> int:
    """Exact partition of {s0 >= t0 >= u0 >= 0} into the 4 unimodular Weyl cones."""
    if s0 - t0 >= t0 - u0:
        if s0 - 2 * t0 + u0 >= t0 - u0:
            return 0  # [(1,0,0), (3,1,0), (1,1,1)]: c1 = s-3t+2u, c2 = t-u, c3 = u
        return 1      # [(3,1,0), (2,1,0), (1,1,1)]: c1 = s-2t+u, c2 = 3t-s-2u, c3 = u
    else:
        if s0 - t0 >= 2 * t0 - s0 - u0:
            return 2  # [(2,1,0), (3,2,0), (1,1,1)]: c1 = 2s-3t+u, c2 = 2t-s-u, c3 = u
        return 3      # [(3,2,0), (1,1,0), (1,1,1)]: c1 = s-t, c2 = 3t-2s-u, c3 = u


def run_probe_2() -> Dict[str, Any]:
    t_start = time.perf_counter()
    all_res = [
        (a, b, c)
        for a in range(12)
        for b in range(12)
        for c in range(12)
        if (a * a + b * b + c * c) % 12 == 2
    ]
    assert len(all_res) == 288

    pool_small = [25, 29, 31, 37, 41, 43, 53]
    pool_composites = [55, 65, 77, 85, 91, 95, 115, 119]
    pool_all = pool_small + pool_composites

    scan_summary: List[Dict[str, Any]] = []
    best_by_d: Dict[int, Dict[str, Any]] = {}

    for d in pool_all:
        assert d % 2 == 1 and d % 3 != 0
        assert (d * d - 1) % 6 == 0
        t_d = time.perf_counter()
        all_mats = euler_mats_for_d(d)
        # Filter once to mats that map at least one candidate ray? Just test each split cleanly.
        d_rec: Dict[str, Any] = {
            "d": d,
            "r": (d * d - 1) // 6,
            "single_density_pct": round(100.0 / (d * d), 5),
            "total_euler_mats": len(all_mats),
            "splits": {},
        }
        chosen_entry = None
        for split_name in ("0split", "2split", "4split"):
            ray_lists = SPLIT_SPECS[split_name]
            sub_covers = []
            ok = True
            for rays in ray_lists:
                good = [R for R in all_mats if maps_rays_to_octant(R, rays)]
                cov = greedy_cover_bitmask(good, all_res, cap=25)
                if cov is None:
                    ok = False
                    break
                sub_covers.append(cov)
            if ok:
                counts = [len(c) for c in sub_covers]
                d_rec["splits"][split_name] = {
                    "ok": True,
                    "counts": counts,
                    "total_mats": sum(counts),
                    "max_subcone": max(counts),
                }
                if chosen_entry is None:
                    chosen_entry = {
                        "d": d,
                        "r": (d * d - 1) // 6,
                        "split": split_name,
                        "rays": [[list(x) for x in rl] for rl in ray_lists],
                        "covers": sub_covers,
                        "counts": counts,
                        "total_mats": sum(counts),
                    }
            else:
                d_rec["splits"][split_name] = {"ok": False}
        d_rec["elapsed_sec"] = round(time.perf_counter() - t_d, 3)
        scan_summary.append(d_rec)
        if chosen_entry is not None:
            best_by_d[d] = chosen_entry

    # Also compute exact density of all 8 composites + {49, 35} for transparency
    all_8_plus_base_density = exact_union_density([49, 35] + pool_composites)

    # Greedy selection of 3-4 most compact moduli maximizing exact union density with {49, 35}
    base_moduli = [49, 35]
    selected: List[int] = []
    cur_density = exact_union_density(base_moduli)
    candidates = sorted(
        best_by_d.values(),
        key=lambda e: (-(1.0 / (e["d"] * e["d"])), e["total_mats"]),
    )
    # Score candidates greedily by marginal union density gain (tie-break by smallest total_mats)
    remaining = [e["d"] for e in candidates]
    for _ in range(4):
        if not remaining:
            break
        best_gain = Fraction(0, 1)
        best_pick = None
        best_mats = 10**9
        for d in remaining:
            new_dens = exact_union_density(base_moduli + selected + [d])
            gain = new_dens - cur_density
            mats_cnt = best_by_d[d]["total_mats"]
            # Prefer higher gain; if density already > 0.35%, still maximize gain with compact covers
            if (gain > best_gain) or (gain == best_gain and mats_cnt < best_mats):
                best_gain = gain
                best_pick = d
                best_mats = mats_cnt
        if best_pick is None:
            break
        selected.append(best_pick)
        remaining.remove(best_pick)
        cur_density = exact_union_density(base_moduli + selected)

    # Also pick an alternative pure-compact set (total_mats <= 40, preferring 0split/2split) if any
    selected_entries = [best_by_d[d] for d in selected]

    # Empirical test on k in [0..10,000] for every selected modulus
    k_max = 10_000
    emp_results: Dict[int, int] = {d: 0 for d in selected}
    # Verify orthogonality + ray positivity for every chosen matrix
    for entry in selected_entries:
        d = entry["d"]
        for rl, cov in zip(entry["rays"], entry["covers"]):
            rays_t = [tuple(x) for x in rl]
            for R in cov:
                Rt = tuple(tuple(row) for row in R)
                assert is_orth_sim(Rt, d), f"Orth failure d={d}: {R}"
                assert maps_rays_to_octant(Rt, rays_t), f"Ray failure d={d}: {R}"

    for k in range(k_max + 1):
        M = 6 * k + 1
        s0, t0, u0 = sum_three_squares_fast(2 * M)
        for entry in selected_entries:
            d = entry["d"]
            r_off = entry["r"]
            sp = entry["split"]
            if sp == "0split":
                idx = 0
            elif sp == "2split":
                idx = 0 if (s0 - t0 >= t0 - u0) else 1
            else:
                idx = pick_subcone_4split(s0, t0, u0)
            cov = entry["covers"][idx]
            hit = False
            for R in cov:
                Rt = tuple(tuple(row) for row in R)
                if hits_congruence(Rt, (s0, t0, u0)):
                    s, t, u = mat_mul_vec(Rt, (s0, t0, u0))
                    x, y, z = sphere_inverse(s, t, u)
                    if x * x + (3 * y * y - y) // 2 + (2 * z * z - z) == d * d * k + r_off:
                        hit = True
                        break
            if not hit:
                emp_results[d] += 1

    # Also test unimodular ray decomposition check across small sphere points
    for s0 in range(0, 12):
        for t0 in range(0, s0 + 1):
            for u0 in range(0, t0 + 1):
                # 4-split exactness
                idx = pick_subcone_4split(s0, t0, u0)
                if idx == 0:
                    c1, c2, c3 = s0 - 3 * t0 + 2 * u0, t0 - u0, u0
                elif idx == 1:
                    c1, c2, c3 = s0 - 2 * t0 + u0, 3 * t0 - s0 - 2 * u0, u0
                elif idx == 2:
                    c1, c2, c3 = 2 * s0 - 3 * t0 + u0, 2 * t0 - s0 - u0, u0
                else:
                    c1, c2, c3 = s0 - t0, 3 * t0 - 2 * s0 - u0, u0
                assert c1 >= 0 and c2 >= 0 and c3 >= 0
                rl = SPLIT_SPECS["4split"][idx]
                assert c1 * rl[0][0] + c2 * rl[1][0] + c3 * rl[2][0] == s0
                assert c1 * rl[0][1] + c2 * rl[1][1] + c3 * rl[2][1] == t0
                assert c1 * rl[0][2] + c2 * rl[1][2] + c3 * rl[2][2] == u0

    union_all = base_moduli + selected
    final_dens = exact_union_density(union_all)
    base_dens = exact_union_density(base_moduli)

    return {
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "base_moduli": base_moduli,
        "base_union_density_num": base_dens.numerator,
        "base_union_density_den": base_dens.denominator,
        "base_union_density_pct": round(100.0 * float(base_dens), 5),
        "all_8_composites_plus_base_density_pct": round(100.0 * float(all_8_plus_base_density), 5),
        "scan_summary": scan_summary,
        "selected_moduli": selected,
        "union_moduli": union_all,
        "union_density_num": final_dens.numerator,
        "union_density_den": final_dens.denominator,
        "union_density_pct": round(100.0 * float(final_dens), 5),
        "empirical_k_max": k_max,
        "empirical_failures_by_d": {str(k): v for k, v in emp_results.items()},
        "selected_covers": selected_entries,
    }


def main() -> None:
    t_start = time.perf_counter()
    p1 = run_probe_1()
    p2 = run_probe_2()
    out = {
        "problem": "OeisA160324.phase5_multilayer_recon",
        "backend": "colab-python-cpu",
        "total_elapsed_sec": round(time.perf_counter() - t_start, 3),
        "probe1_multilayer_and_r3": p1,
        "probe2_conjecture1_density_boost": p2,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
