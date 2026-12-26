"""Phase 3 reconnaissance sieve for OEIS A160324 Conjecture 4 & 2.

Verifies the exact 6-permutation covering criterion:
    2 * min(d1, d2) <= m - 2  and  |d1 - d2| <= m - 2
where d1 = tri(a) - tri(b), d2 = tri(b) - tri(c) for canonical (a >= b >= c, no 1s),
measures Q_single_4perm(m), Q_single_6perm(m), gap_6perm_balanced_union(m),
gap_adv_mod3(m), multi_layer_union_gaps(m), and prints exact diagnostics for
the isolated canonical-union gaps at (m=4, Q=33) and (m=6, Q=8).

Designed for Google Colab (Numba JIT) or local Python execution with no
local machine paths embedded in output JSON.
"""

from __future__ import annotations

import json
import math
import time
from typing import Dict, List, Tuple

try:
    from numba import njit
    HAS_NUMBA = True
except ImportError:
    HAS_NUMBA = False


def tri(x: int) -> int:
    return x * (x - 1) // 2


def poly(k: int, x: int) -> int:
    return (k - 2) * tri(x) + x


def split_tri_mod3(a: int) -> Tuple[int, int, int]:
    """Exact mod-3 triangular split for a >= 4 with max term <= ~4/9 tri(a)."""
    if a < 4:
        return (a, 0, 0)
    k, r = divmod(a, 3)
    if r == 0:
        rep = (2 * k, 2 * k, k + 1)
    elif r == 1:
        rep = (2 * k + 1, 2 * k + 1, 0 if k == 1 else k)
    else:
        rep = (2 * k + 2, 2 * k + 1, k + 1)
    rep = tuple(sorted((0 if x == 1 else x for x in rep), reverse=True))
    assert tri(rep[0]) + tri(rep[1]) + tri(rep[2]) == tri(a)
    return rep


def verify_exact_6perm_criterion(max_x: int = 35) -> Dict[str, object]:
    """Verify max consecutive gap among the 6 permutation offsets equals max(2*min(d1,d2), |d1-d2|)."""
    checked = 0
    violations = 0
    for a in range(0, max_x):
        if a == 1:
            continue
        ta = tri(a)
        for b in range(0, a + 1):
            if b == 1:
                continue
            tb = tri(b)
            for c in range(0, b + 1):
                if c == 1:
                    continue
                tc = tri(c)
                d1 = ta - tb
                d2 = tb - tc
                offs = sorted([
                    tb + 2 * tc,
                    ta + 2 * tc,
                    tc + 2 * tb,
                    ta + 2 * tb,
                    tc + 2 * ta,
                    tb + 2 * ta,
                ])
                max_step = max(offs[i + 1] - offs[i] for i in range(5))
                formula = max(2 * min(d1, d2), abs(d1 - d2))
                checked += 1
                if max_step != formula:
                    violations += 1
    return {"checked_triples": checked, "violations": violations}


def build_canonical_reps(q_max: int) -> List[List[Tuple[int, int, int]]]:
    x_max = int(math.sqrt(float(2 * q_max))) + 3
    reps: List[List[Tuple[int, int, int]]] = [[] for _ in range(q_max + 1)]
    for a in range(0, x_max):
        if a == 1:
            continue
        ta = tri(a)
        if ta > q_max:
            break
        for b in range(0, a + 1):
            if b == 1:
                continue
            tb = tri(b)
            if ta + tb > q_max:
                break
            for c in range(0, b + 1):
                if c == 1:
                    continue
                q = ta + tb + tri(c)
                if q <= q_max:
                    reps[q].append((a, b, c))
    return reps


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


def find_exact_witness(m: int, n: int) -> List[int]:
    """Find an exact witness [m, n, x1, x2, x3, r] with 0 <= r <= m - 3."""
    x_lim = int(math.sqrt(float(2 * n) / max(1, m - 1))) + 4
    for x1 in range(x_lim + 1):
        p1 = poly(m + 1, x1)
        if p1 > n:
            break
        for x2 in range(x_lim + 1):
            p2 = poly(m + 2, x2)
            if p1 + p2 > n:
                break
            rem = n - (p1 + p2)
            # Estimate x3
            for x3 in range(x_lim + 1):
                p3 = poly(m + 3, x3)
                if p3 > rem:
                    break
                r = rem - p3
                if 0 <= r <= m - 3:
                    return [m, n, x1, x2, x3, r]
    raise RuntimeError(f"No witness found for m={m}, n={n}")


def run_recon() -> Dict[str, object]:
    t0 = time.time()
    m_list = [4, 5, 6, 7, 8, 10, 12, 15, 20, 25, 30, 40, 50, 60, 80, 100, 120]
    q_max_all = max(3 * m * m for m in [4, 5, 6, 7, 8, 10, 12, 15, 20, 25, 30, 40, 50])
    # Cap giant canonical rep table at Q = 15,000 while keeping Q <= 3*m^2 for m <= 70
    q_cap = 15000
    reps = build_canonical_reps(q_cap)
    six_perm_check = verify_exact_6perm_criterion(35)

    results = []
    for m in m_list:
        lim = m - 2
        q_target = min(q_cap, 3 * m * m)
        # Thresholds Q_single_4perm and Q_single_6perm
        q4 = 0
        for q in range(3, q_target + 1):
            if any(tri(a) - tri(c) <= lim for (a, b, c) in reps[q]):
                q4 = q
            else:
                break
        q6 = 0
        for q in range(3, q_target + 1):
            if any(
                2 * min(tri(a) - tri(b), tri(b) - tri(c)) <= lim
                and abs((tri(a) - tri(b)) - (tri(b) - tri(c))) <= lim
                for (a, b, c) in reps[q]
            ):
                q6 = q
            else:
                break

        # Union of all 6-perm balanced triples across Q <= min(q_cap, 3*m^2)
        q_scan = min(q_cap, max(8 * m, m * m // 2), 8000)
        n_lim = (m - 1) * q_scan
        ivs_bal = [(0, m * (m + 1))]
        for q in range(3, q_scan + 1):
            for (a, b, c) in reps[q]:
                d1 = tri(a) - tri(b)
                d2 = tri(b) - tri(c)
                if 2 * min(d1, d2) <= lim and abs(d1 - d2) <= lim:
                    bmin = (m - 1) * q + (tri(b) + 2 * tri(c)) + (a + b + c)
                    z = (a == 0) + (b == 0) + (c == 0)
                    bmax = (m - 1) * q + (tri(b) + 2 * tri(a)) + (a + b + c) + z
                    ivs_bal.append((bmin, bmax + m - 3))
        gap_bal = first_gap(ivs_bal, n_lim)

        # Adversarial max-ta witness with mod-3 split on (a, 0, 0) for Q >= 4
        q_adv_lim = min(q_cap, max(20 * m, 200))
        n_adv_lim = (m - 1) * q_adv_lim
        ivs_adv = [(0, 3 * m + 3)] + intervals_6perm_flips(m, 3, 0, 0)
        for q in range(4, q_adv_lim + 1):
            non_triv = [t for t in reps[q] if not (t[1] == 0 and t[2] == 0)]
            if non_triv:
                t_pick = max(non_triv, key=lambda t: (t[0], t[1]))
            else:
                t_pick = split_tri_mod3(reps[q][0][0])
            ivs_adv.extend(intervals_6perm_flips(m, *t_pick))
        gap_adv = first_gap(ivs_adv, n_adv_lim)

        # Full multi-layer canonical union (using Bmin..Bmax+m-3 per triple vs exact 6-perm)
        multi_q_lim = min(q_cap, max(6 * m, 150))
        n_multi_lim = (m - 1) * multi_q_lim
        ivs_union = [(0, 3 * m + 3)]
        for q in range(3, multi_q_lim + 1):
            for (a, b, c) in reps[q]:
                ivs_union.extend(intervals_6perm_flips(m, a, b, c))
        gap_union = first_gap(ivs_union, n_multi_lim)

        results.append({
            "m": m,
            "q_target_capped": q_target,
            "q_single_4perm": q4,
            "q_single_6perm": q6,
            "q_single_6perm_over_m": round(q6 / m, 4),
            "gap_6perm_balanced_union": gap_bal,
            "gap_bal_over_m2": round(gap_bal / (m * m), 4),
            "gap_adv_mod3": gap_adv,
            "gap_adv_mod3_over_m2": round(gap_adv / (m * m), 4),
            "multi_layer_union_first_gap": gap_union,
            "multi_layer_n_limit": n_multi_lim,
            "multi_layer_fully_covered": gap_union > n_multi_lim,
        })

    # Exact diagnostic for the isolated single-level canonical union gaps at (m=4, Q=33) and (m=6, Q=8)
    diag = []
    for (m_d, q_d) in [(4, 33), (6, 8)]:
        ivs_q = []
        for (a, b, c) in reps[q_d]:
            ivs_q.extend(intervals_6perm_flips(m_d, a, b, c))
        lo_q = min(lo for lo, _ in ivs_q)
        hi_q = max(hi for _, hi in ivs_q)
        cov_q = set()
        for lo, hi in ivs_q:
            cov_q.update(range(lo, hi + 1))
        missed = sorted(n for n in range(lo_q, hi_q + 1) if n not in cov_q)
        covering_witnesses = [find_exact_witness(m_d, n) for n in missed[:5]]
        diag.append({
            "m": m_d,
            "Q": q_d,
            "single_Q_range": [lo_q, hi_q],
            "canonical_rep_count": len(reps[q_d]),
            "canonical_reps": [list(t) for t in reps[q_d]],
            "missed_n_inside_Q": missed,
            "covered_in_full_conjecture_by": covering_witnesses,
        })

    elapsed = round(time.time() - t0, 3)
    return {
        "problem": "OeisA160324.conjecture4_phase3_recon",
        "backend": "numba-cpu" if HAS_NUMBA else "python-cpu",
        "elapsed_sec": elapsed,
        "q_cap": q_cap,
        "six_perm_criterion_check": six_perm_check,
        "results": results,
        "isolated_gap_diagnostics": diag,
    }


if __name__ == "__main__":
    out = run_recon()
    print(json.dumps(out, indent=2))
