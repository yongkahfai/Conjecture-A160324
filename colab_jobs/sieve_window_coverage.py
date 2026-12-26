#!/usr/bin/env python3
"""GPU/CPU sieve for OEIS A160324 Conjecture 4 (Zhi-Wei Sun, Aug 21 2009), incl. Patch v1.1.

Exact upstream definition (FormalConjectures/OEIS/160324.lean):
    polygonalNumber k x = (k - 2) * (x * (x - 1) // 2) + x   (x >= 0)

Conjecture 4:
    For all m > 2 and n >= 0, there exist x1, x2, x3, r in N with r <= m - 3 such that
        n = polygonalNumber (m + 1) x1
          + polygonalNumber (m + 2) x2
          + polygonalNumber (m + 3) x3
          + r.

What this script computes:
    1. Patch v1.1 ordered triangular benchmark: first gap N_tri(m) under x1 >= x2 >= x3
       (equivalently T1 >= T2 >= T3) and ratio N_tri(m) / m^2.
    2. Full unrestricted sieve verification for 0 <= n <= n_max (counterexample check,
       minimum representation count min_ways, and raw_zeros when r = 0).
    3. Permutation-overlap covering stats for Q = T1 + T2 + T3 mod (m - 1).
    4. Exports both:
       - window_coverage_summary.json (Patch v1.1 schema)
       - bounded_witnesses_*.json (exact [m, n, x1, x2, x3, r] witnesses for pytest)
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np

try:
    from numba import njit  # type: ignore

    HAS_NUMBA = True
except Exception:
    HAS_NUMBA = False


def polygonal_number(k: int, x: int) -> int:
    """Exact integer definition matching OeisA160324.polygonalNumber."""
    return (k - 2) * (x * (x - 1) // 2) + x


def triangular(x: int) -> int:
    """Exact triangular number T(x) = x * (x - 1) // 2."""
    return x * (x - 1) // 2


def polygonal_table(k: int, n_max: int) -> np.ndarray:
    """All polygonalNumber(k, x) <= n_max as sorted int64 array."""
    a = k - 2
    x_bound = int(math.isqrt(2 * n_max // max(a, 1))) + 3
    xs = np.arange(x_bound + 1, dtype=np.int64)
    vals = a * (xs * (xs - 1) // 2) + xs
    return vals[vals <= n_max]


def detect_backend() -> str:
    """Detect fastest available backend (Colab GPU / Numba / NumPy CPU)."""
    try:
        import cupy as cp  # type: ignore

        _ = cp.cuda.runtime.getDeviceCount()
        return "cupy"
    except Exception:
        pass
    try:
        import torch  # type: ignore

        if torch.cuda.is_available():
            return "torch-cuda"
    except Exception:
        pass
    if HAS_NUMBA:
        return "numba-cpu"
    return "numpy-cpu"


if HAS_NUMBA:

    @njit
    def _poly_nb(k: int, x: int) -> int:
        return (k - 2) * (x * (x - 1) // 2) + x

    @njit
    def _ordered_tri_coverage_limit_nb(m: int, max_x: int) -> int:
        limit_n = _poly_nb(m + 1, max_x)
        covered = np.zeros(limit_n + 1, dtype=np.uint8)
        for x1 in range(max_x + 1):
            p1 = _poly_nb(m + 1, x1)
            if p1 > limit_n:
                break
            for x2 in range(x1 + 1):
                p12 = p1 + _poly_nb(m + 2, x2)
                if p12 > limit_n:
                    break
                for x3 in range(x2 + 1):
                    base_val = p12 + _poly_nb(m + 3, x3)
                    if base_val > limit_n:
                        break
                    max_r = min(m - 3, limit_n - base_val)
                    for r in range(max_r + 1):
                        covered[base_val + r] = 1
        for n in range(limit_n + 1):
            if covered[n] == 0:
                return n
        return -1


def ordered_tri_coverage_limit(m: int, max_x: int) -> Tuple[int, int]:
    """Return (first_gap_or_neg1, limit_n) under ordered constraint x1 >= x2 >= x3."""
    limit_n = polygonal_number(m + 1, max_x)
    if HAS_NUMBA:
        return int(_ordered_tri_coverage_limit_nb(m, max_x)), limit_n

    # Fast vectorized NumPy fallback for local Windows Python without Numba
    xs = np.arange(max_x + 1, dtype=np.int64)
    ts = xs * (xs - 1) // 2
    p1 = (m - 1) * ts + xs
    p2 = m * ts + xs
    p3 = (m + 1) * ts + xs

    # Mark base sums p1[x1] + p2[x2] + p3[x3] for x1 >= x2 >= x3
    raw = np.zeros(limit_n + 1, dtype=np.int32)
    for x1 in range(max_x + 1):
        v1 = int(p1[x1])
        if v1 > limit_n:
            break
        for x2 in range(x1 + 1):
            v12 = v1 + int(p2[x2])
            if v12 > limit_n:
                break
            p3_slice = p3[: x2 + 1]
            bases = v12 + p3_slice
            bases = bases[bases <= limit_n]
            if bases.size:
                raw[bases] += 1

    # Sliding window sum over r in [0, m - 3] (window width w = m - 2)
    w = m - 2
    csum = np.empty(limit_n + 2, dtype=np.int64)
    csum[0] = 0
    np.cumsum(raw, out=csum[1:], dtype=np.int64)
    idx = np.arange(limit_n + 1)
    lo = np.maximum(0, idx - (w - 1))
    win = csum[idx + 1] - csum[lo]
    gaps = np.flatnonzero(win == 0)
    return (int(gaps[0]) if gaps.size else -1), limit_n


def compute_counts_cpu(m: int, n_max: int) -> Tuple[np.ndarray, np.ndarray]:
    """Compute exact raw counts (before remainder window) and windowed counts for [0, n_max]."""
    p1 = polygonal_table(m + 1, n_max)
    p2 = polygonal_table(m + 2, n_max)
    p3 = polygonal_table(m + 3, n_max)

    size = n_max + 1
    pair = np.zeros(size, dtype=np.int32)
    chunk = 64
    for i in range(0, len(p1), chunk):
        sums = (p1[i : i + chunk, None] + p2[None, :]).ravel()
        sums = sums[sums <= n_max]
        if sums.size:
            pair += np.bincount(sums, minlength=size).astype(np.int32)

    raw = np.zeros(size, dtype=np.int32)
    nz = np.flatnonzero(pair)
    nz_counts = pair[nz]
    for v in p3:
        v_int = int(v)
        valid_mask = nz + v_int <= n_max
        if not np.any(valid_mask):
            break
        raw[nz[valid_mask] + v_int] += nz_counts[valid_mask]

    w = m - 2
    csum = np.empty(size + 1, dtype=np.int64)
    csum[0] = 0
    np.cumsum(raw, out=csum[1:], dtype=np.int64)
    idx = np.arange(size)
    lo = np.maximum(0, idx - (w - 1))
    win = csum[idx + 1] - csum[lo]
    return raw, win


def compute_counts_torch_cuda(m: int, n_max: int) -> Tuple[np.ndarray, np.ndarray]:
    """GPU-accelerated count sieve using PyTorch CUDA (for Colab T4/L4/A100)."""
    import torch  # type: ignore

    device = torch.device("cuda")
    p1 = torch.from_numpy(polygonal_table(m + 1, n_max)).to(device)
    p2 = torch.from_numpy(polygonal_table(m + 2, n_max)).to(device)
    p3 = torch.from_numpy(polygonal_table(m + 3, n_max)).to(device)

    size = n_max + 1
    pair = torch.zeros(size, dtype=torch.int64, device=device)
    chunk = 128
    for i in range(0, p1.numel(), chunk):
        sums = (p1[i : i + chunk, None] + p2[None, :]).reshape(-1)
        sums = sums[sums <= n_max]
        if sums.numel():
            pair.scatter_add_(0, sums, torch.ones_like(sums, dtype=torch.int64))

    raw = torch.zeros(size, dtype=torch.int64, device=device)
    nz = torch.nonzero(pair, as_tuple=False).squeeze(-1)
    nz_counts = pair[nz]
    for v in p3.tolist():
        idx_shift = nz + v
        mask = idx_shift <= n_max
        if not torch.any(mask):
            break
        raw.scatter_add_(0, idx_shift[mask], nz_counts[mask])

    w = m - 2
    csum = torch.zeros(size + 1, dtype=torch.int64, device=device)
    csum[1:] = torch.cumsum(raw, dim=0)
    idx = torch.arange(size, device=device)
    lo = torch.clamp(idx - (w - 1), min=0)
    win = csum[idx + 1] - csum[lo]
    return raw.cpu().numpy(), win.cpu().numpy()


def find_witnesses_for_m(m: int, n_max: int) -> List[List[int]]:
    """Find one exact witness [m, n, x1, x2, x3, r] for every n in [0, n_max]."""
    p1 = polygonal_table(m + 1, n_max)
    p2 = polygonal_table(m + 2, n_max)
    p3 = polygonal_table(m + 3, n_max)

    rep: Dict[int, Tuple[int, int, int]] = {}
    pair_rep: Dict[int, Tuple[int, int]] = {}
    for x1, v1 in enumerate(p1.tolist()):
        for x2, v2 in enumerate(p2.tolist()):
            s = v1 + v2
            if s > n_max:
                break
            if s not in pair_rep:
                pair_rep[s] = (x1, x2)

    for s, (x1, x2) in sorted(pair_rep.items()):
        for x3, v3 in enumerate(p3.tolist()):
            t = s + v3
            if t > n_max:
                break
            if t not in rep:
                rep[t] = (x1, x2, x3)

    witnesses: List[List[int]] = []
    w_max = m - 3
    for n in range(n_max + 1):
        found = None
        for r in range(min(w_max, n) + 1):
            s = n - r
            if s in rep:
                x1, x2, x3 = rep[s]
                found = [m, n, x1, x2, x3, r]
                break
        if found is None:
            raise RuntimeError(f"COUNTEREXAMPLE FOUND: m={m}, n={n}")
        witnesses.append(found)
    return witnesses


def analyze_permutation_covering(m: int, q_max: int = 200) -> Dict[str, object]:
    """Check whether permuting (x1, x2, x3) with T1+T2+T3=Q covers all residues mod (m-1)."""
    mod = m - 1
    t_vals = []
    x = 0
    while True:
        t = triangular(x)
        if t > q_max:
            break
        t_vals.append((x, t))
        x += 1

    triples_by_q: Dict[int, List[Tuple[int, int, int]]] = {}
    for i, (x1, t1) in enumerate(t_vals):
        for j in range(i + 1):
            x2, t2 = t_vals[j]
            if t1 + t2 > q_max:
                break
            for k in range(j + 1):
                x3, t3 = t_vals[k]
                q = t1 + t2 + t3
                if q > q_max:
                    break
                triples_by_q.setdefault(q, []).append((x1, x2, x3))

    def perm_covered_residues(triple: Tuple[int, int, int]) -> int:
        a, b, c = triple
        perms = {
            (a, b, c), (a, c, b),
            (b, a, c), (b, c, a),
            (c, a, b), (c, b, a),
        }
        covered = set()
        for px1, px2, px3 in perms:
            shift = triangular(px2) + 2 * triangular(px3) + (px1 + px2 + px3)
            for r in range(m - 2):
                covered.add((shift + r) % mod)
        return len(covered)

    single_triple_gap_q: List[int] = []
    all_triples_gap_q: List[int] = []

    for q in range(q_max + 1):
        triples = triples_by_q.get(q, [])
        if not triples:
            all_triples_gap_q.append(q)
            continue
        if not any(perm_covered_residues(tr) == mod for tr in triples):
            single_triple_gap_q.append(q)
        union_cov = set()
        for tr in triples:
            a, b, c = tr
            for px1, px2, px3 in {
                (a, b, c), (a, c, b),
                (b, a, c), (b, c, a),
                (c, a, b), (c, b, a),
            }:
                shift = triangular(px2) + 2 * triangular(px3) + (px1 + px2 + px3)
                for r in range(m - 2):
                    union_cov.add((shift + r) % mod)
        if len(union_cov) < mod:
            all_triples_gap_q.append(q)

    return {
        "m": m,
        "q_max": q_max,
        "modulus_m_minus_1": mod,
        "single_triple_gap_count": len(single_triple_gap_q),
        "single_triple_gap_max_q": max(single_triple_gap_q) if single_triple_gap_q else None,
        "all_triples_gap_count": len(all_triples_gap_q),
        "all_triples_gap_max_q": max(all_triples_gap_q) if all_triples_gap_q else None,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Sieve OEIS A160324 Conjecture 4 (Patch v1.1)")
    parser.add_argument("--local-smoke", action="store_true", help="Fast local smoke test")
    parser.add_argument("--m-values", type=str, default="", help="Comma-separated m values")
    parser.add_argument("--m-min", type=int, default=3)
    parser.add_argument("--m-max", type=int, default=50)
    parser.add_argument("--n-max", type=int, default=500_000)
    parser.add_argument("--cert-m-max", type=int, default=6)
    parser.add_argument("--cert-n-max", type=int, default=120)
    parser.add_argument("--q-max", type=int, default=120)
    parser.add_argument("--out-dir", type=str, default="")
    parser.add_argument("--cert-name", type=str, default="bounded_witnesses_smoke.json")
    args = parser.parse_args()

    if args.local_smoke:
        test_m_values = [3, 4, 5, 6, 7, 8, 10, 12]
        args.n_max = 10_000
        args.cert_m_max = 6
        args.cert_n_max = 120
        args.q_max = 120
        ordered_max_x_fn = lambda m: max(40, 3 * m)
    elif args.m_values:
        test_m_values = [int(x.strip()) for x in args.m_values.split(",") if x.strip()]
        ordered_max_x_fn = lambda m: max(80, 4 * m)
    else:
        test_m_values = list(range(args.m_min, args.m_max + 1))
        ordered_max_x_fn = lambda m: max(80, 4 * m)

    out_dir = Path(
        args.out_dir
        if args.out_dir
        else ("/content/certificates" if os.path.exists("/content") else "certificates")
    )
    out_dir.mkdir(parents=True, exist_ok=True)

    backend = detect_backend()
    print(f"[sieve] backend={backend} | numba={HAS_NUMBA} | m={test_m_values} | n_max={args.n_max:,}")
    t0 = time.perf_counter()

    if HAS_NUMBA:
        _ = ordered_tri_coverage_limit(4, 10)

    header = (
        f"{'m':>4} | {'Ordered Gap N_tri(m)':>22} | {'N_tri / m^2':>12} | "
        f"{'Full Check Limit':>16} | {'Counterexample':>14} | {'Min Ways':>8} | {'Raw0':>6}"
    )
    print(header)
    print("-" * len(header))

    counterexamples: List[Dict[str, int]] = []
    summary_results: List[Dict[str, object]] = []
    perm_stats: List[Dict[str, object]] = []

    use_torch = backend == "torch-cuda"

    for m in test_m_values:
        max_x = ordered_max_x_fn(m)
        first_gap, ordered_limit_n = ordered_tri_coverage_limit(m, max_x)
        ratio = (first_gap / (m * m)) if first_gap != -1 else None

        if use_torch:
            raw, win = compute_counts_torch_cuda(m, args.n_max)
        else:
            raw, win = compute_counts_cpu(m, args.n_max)

        zero_idx = np.flatnonzero(win == 0)
        first_ce = int(zero_idx[0]) if zero_idx.size > 0 else -1
        if zero_idx.size > 0:
            for z in zero_idx[:10]:
                counterexamples.append({"m": m, "n": int(z)})

        min_ways = int(win.min())
        min_slack_n = int(np.argmin(win))
        raw_zeros = int(np.sum(raw == 0))

        gap_str = f">{ordered_limit_n}" if first_gap == -1 else str(first_gap)
        ratio_str = "FULL" if ratio is None else f"{ratio:.3f}"
        ce_str = "NONE (PASS)" if first_ce == -1 else f"FAIL @ {first_ce}"
        print(
            f"{m:>4} | {gap_str:>22} | {ratio_str:>12} | "
            f"{args.n_max:>16,} | {ce_str:>14} | {min_ways:>8} | {raw_zeros:>6}"
        )

        summary_results.append({
            "m": m,
            "ordered_x_limit": max_x,
            "ordered_n_limit": ordered_limit_n,
            "first_ordered_gap": int(first_gap),
            "ratio_over_m2": round(ratio, 4) if ratio is not None else None,
            "full_verify_limit": args.n_max,
            "counterexample": first_ce,
            "min_representations": min_ways,
            "arg_min_slack_n": min_slack_n,
            "raw_zero_count_no_r": raw_zeros,
        })

        if 4 <= m <= 12:
            perm_stats.append(analyze_permutation_covering(m, q_max=args.q_max))

    # Build compact exact witness certificate for bounded (m, n)
    cert_witnesses: List[List[int]] = []
    cert_ranges: List[Dict[str, int]] = []
    for m in test_m_values:
        if m <= args.cert_m_max:
            ws = find_witnesses_for_m(m, args.cert_n_max)
            cert_witnesses.extend(ws)
            cert_ranges.append({"m": m, "n_min": 0, "n_max": args.cert_n_max})

    elapsed = round(time.perf_counter() - t0, 3)

    # Export Patch v1.1 summary JSON
    summary_path = out_dir / "window_coverage_summary.json"
    summary_path.write_text(
        json.dumps(
            {
                "problem": "OeisA160324.conjecture4",
                "backend": backend,
                "elapsed_sec": elapsed,
                "results": summary_results,
                "permutation_covering": perm_stats,
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    # Export exact witness certificate JSON
    cert_path = out_dir / args.cert_name
    cert_path.write_text(
        json.dumps(
            {
                "problem": "OeisA160324.conjecture4",
                "definition": "polygonalNumber k x = (k - 2) * (x * (x - 1) // 2) + x",
                "backend": backend,
                "elapsed_seconds": elapsed,
                "counterexamples": counterexamples,
                "certified_ranges": cert_ranges,
                "witnesses": cert_witnesses,
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    print(f"\n[sieve] Done in {elapsed:.2f}s | counterexamples={len(counterexamples)}")
    print(f"  Summary : {summary_path}")
    print(f"  Witnesses ({len(cert_witnesses)}): {cert_path}")
    if perm_stats:
        print(f"[perm-cover] Single-triple / union gap summary (Q <= {args.q_max}):")
        for ps in perm_stats[:6]:
            print(
                f"  m={ps['m']:2d} (mod {ps['modulus_m_minus_1']:2d}): "
                f"single_gaps={ps['single_triple_gap_count']} (maxQ={ps['single_triple_gap_max_q']}), "
                f"union_gaps={ps['all_triples_gap_count']} (maxQ={ps['all_triples_gap_max_q']})"
            )

    return 0 if not counterexamples else 2


if __name__ == "__main__":
    sys.exit(main())
