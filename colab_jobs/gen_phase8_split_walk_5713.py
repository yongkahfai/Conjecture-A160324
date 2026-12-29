#!/usr/bin/env python3
"""Deterministic generator & certificate exporter for Phase 8 (v7.0):
Split-Prime Same-Sphere Walk Theorem for OEIS A160324 Conjecture 1 on {5, 7, 13}.

Self-contained (zero external dependencies beyond Python stdlib).
Exports:
  - certificates/phase8_split_walk_5713.json  (--export-json)
  - proofs/OeisA160324_SplitWalkW4_S1..S4.lean (--emit-lean)
  - proofs/OeisA160324_SplitWalkData.lean? No: emits compact Layer 2/3 data tables
    directly into proofs/OeisA160324_SplitWalk5713.lean when --emit-l23 is passed,
    or prints JSON summary so the hand-crafted Lean theorems stay concise.

Strictly mod 36 (ZERO mod 25, mod 49, mod 108, mod 169).
Zero-tie-breaking closed-cone pure Farkas certificates for Layers 2 & 3.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import time
from typing import Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "certificates" / "phase8_split_walk_5713.json"
PROOFS_DIR = ROOT / "proofs"

Mat3 = Tuple[Tuple[int, int, int], Tuple[int, int, int], Tuple[int, int, int]]
Vec3 = Tuple[int, int, int]
I3: Mat3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

# Closed Weyl triangle T = {(s, t, u) : s >= t >= u >= 0, s >= 1}
T_WALLS: Tuple[Vec3, Vec3, Vec3] = ((1, -1, 0), (0, 1, -1), (0, 0, 1))

# Exact 4-way subdivision of T (4tri)
TRIS_4: Tuple[Tuple[Vec3, Vec3, Vec3], ...] = (
    ((1, 0, 0), (2, 1, 0), (2, 1, 1)),
    ((2, 1, 0), (1, 1, 0), (2, 1, 1)),
    ((2, 1, 1), (1, 1, 0), (2, 2, 1)),
    ((2, 1, 1), (2, 2, 1), (1, 1, 1)),
)


# =============================================================================
# 1. Exact O_3(Z) (48 signed permutations) & primitive Euler split operators
# =============================================================================

def gen_o3z() -> List[Mat3]:
    mats: List[Mat3] = []
    for perm in itertools.permutations((0, 1, 2)):
        for signs in itertools.product((-1, 1), repeat=3):
            M = [[0, 0, 0] for _ in range(3)]
            for r in range(3):
                M[r][perm[r]] = signs[r]
            mats.append(tuple(tuple(row) for row in M))  # type: ignore[misc]
    assert len(mats) == 48
    return mats


O3Z: List[Mat3] = gen_o3z()


def euler_mat(a: int, b: int, c: int, d: int) -> Mat3:
    return (
        (a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)),
        (2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)),
        (2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d),
    )


def mat_mul(A: Mat3, B: Mat3) -> Mat3:
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3))
        for i in range(3)
    )  # type: ignore[return-value]


def mat_vec(A: Mat3, v: Vec3) -> Vec3:
    return (
        A[0][0] * v[0] + A[0][1] * v[1] + A[0][2] * v[2],
        A[1][0] * v[0] + A[1][1] * v[1] + A[1][2] * v[2],
        A[2][0] * v[0] + A[2][1] * v[1] + A[2][2] * v[2],
    )


def is_sim_orth(A: Mat3, d: int) -> bool:
    d2 = d * d
    for i in range(3):
        for j in range(3):
            s = sum(A[k][i] * A[k][j] for k in range(3))
            if s != (d2 if i == j else 0):
                return False
    return True


def canon_proj(v: Vec3, p: int) -> Optional[Vec3]:
    w = (v[0] % p, v[1] % p, v[2] % p)
    for x in w:
        if x != 0:
            inv = pow(x, -1, p)
            return ((w[0] * inv) % p, (w[1] * inv) % p, (w[2] * inv) % p)
    return None


def norm_sq_mod(v: Vec3, p: int) -> int:
    return (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]) % p


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def gen_prime_split_ops(p: int) -> List[Dict]:
    """Return canonical list of p+1 primitive Euler matrices R with R^T R = p^2 I_3,
    including exact rank-1 column vector u and column multipliers (k0, k1, k2) mod p."""
    lim = math.isqrt(p)
    by_ker: Dict[Vec3, Dict] = {}
    for a in range(-lim, lim + 1):
        rem1 = p - a * a
        if rem1 < 0:
            continue
        l1 = math.isqrt(rem1)
        for b in range(-l1, l1 + 1):
            rem2 = rem1 - b * b
            if rem2 < 0:
                continue
            l2 = math.isqrt(rem2)
            for c in range(-l2, l2 + 1):
                rem3 = rem2 - c * c
                if rem3 < 0:
                    continue
                d = math.isqrt(rem3)
                if d * d != rem3:
                    continue
                for ds in ((d,) if d == 0 else (d, -d)):
                    if (a, b, c, ds) == (0, 0, 0, 0):
                        continue
                    R = euler_mat(a, b, c, ds)
                    if all(x % p == 0 for row in R for x in row):
                        continue
                    nz_row = None
                    for row in R:
                        cr = canon_proj(row, p)
                        if cr is not None:
                            nz_row = cr
                            break
                    assert nz_row is not None
                    if not all(
                        (cr := canon_proj(row, p)) is None or cr == nz_row
                        for row in R
                    ):
                        continue
                    assert norm_sq_mod(nz_row, p) == 0
                    if nz_row not in by_ker:
                        assert is_sim_orth(R, p)
                        # Extract canonical nonzero column u & exact multipliers ks mod p
                        u_vec = None
                        for j in range(3):
                            col = (R[0][j] % p, R[1][j] % p, R[2][j] % p)
                            cu = canon_proj(col, p)
                            if cu is not None:
                                u_vec = cu
                                break
                        assert u_vec is not None
                        assert norm_sq_mod(u_vec, p) == 0
                        # First nonzero coordinate of u_vec is 1
                        piv = 0 if u_vec[0] == 1 else (1 if u_vec[1] == 1 else 2)
                        ks = [R[piv][j] % p for j in range(3)]
                        for i in range(3):
                            for j in range(3):
                                assert R[i][j] % p == (ks[j] * u_vec[i]) % p
                        by_ker[nz_row] = {
                            "kline": list(nz_row),
                            "mat": [list(row) for row in R],
                            "u": list(u_vec),
                            "ks": ks,
                        }
    assert len(by_ker) == p + 1
    return [by_ker[k] for k in sorted(by_ker.keys())]


def mat_from_list(m: Sequence[Sequence[int]]) -> Mat3:
    return ((m[0][0], m[0][1], m[0][2]),
            (m[1][0], m[1][1], m[1][2]),
            (m[2][0], m[2][1], m[2][2]))


def proj_points_mod(p: int) -> List[Vec3]:
    pts = [(1, y, z) for y in range(p) for z in range(p)]
    pts += [(0, 1, z) for z in range(p)]
    pts.append((0, 0, 1))
    assert len(pts) == p * p + p + 1
    return pts


def get_valid_states(ops: List[Dict], p: int) -> List[Dict]:
    out: List[Dict] = []
    for sig in proj_points_mod(p):
        q = norm_sq_mod(sig, p)
        if q != 0 and legendre(-q, p) == 1:
            op_idxs = [
                oi for oi, op in enumerate(ops)
                if sum(op["kline"][k] * sig[k] for k in range(3)) % p == 0
            ]
            assert len(op_idxs) == 2
            # Verify exact divisibility and tangent-line algebra
            for oi in op_idxs:
                R = mat_from_list(ops[oi]["mat"])
                w = mat_vec(R, sig)
                assert all(x % p == 0 for x in w)
                pvec = ((w[0] // p) % p, (w[1] // p) % p, (w[2] // p) % p)
                u = tuple(ops[oi]["u"])
                assert sum(pvec[k] * u[k] for k in range(3)) % p == 0
                assert norm_sq_mod(pvec, p) == q
            out.append({"sigma": list(sig), "ops": op_idxs})
    assert len(out) == p * (p + 1) // 2
    return out


def tangent_line_set(op: Dict, sigma: Vec3, p: int) -> frozenset[Vec3]:
    R = mat_from_list(op["mat"])
    w = mat_vec(R, sigma)
    pvec = ((w[0] // p) % p, (w[1] // p) % p, (w[2] // p) % p)
    u = op["u"]
    pts = frozenset(
        canon_proj((pvec[0] + t * u[0], pvec[1] + t * u[1], pvec[2] + t * u[2]), p)
        for t in range(p)
    )
    assert None not in pts and len(pts) == p
    return pts  # type: ignore[return-value]


# =============================================================================
# 2. Exact Carathéodory / Farkas Certificate Solver (Zero scipy!)
# =============================================================================

def _lcm(a: int, b: int) -> int:
    return math.lcm(a, b)


def _solve_3x3(cols: Tuple[Vec3, Vec3, Vec3], rhs: Vec3) -> Optional[Tuple[Fraction, Fraction, Fraction]]:
    c0, c1, c2 = cols
    def det3(a: Vec3, b: Vec3, c: Vec3) -> int:
        return (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            - b[0] * (a[1] * c[2] - a[2] * c[1])
            + c[0] * (a[1] * b[2] - a[2] * b[1])
        )
    D = det3(c0, c1, c2)
    if D == 0:
        return None
    x0 = Fraction(det3(rhs, c1, c2), D)
    x1 = Fraction(det3(c0, rhs, c2), D)
    x2 = Fraction(det3(c0, c1, rhs), D)
    return (x0, x1, x2)


def _to_int_mults(fracs: Dict[int, Fraction]) -> Dict[int, int]:
    den = 1
    for v in fracs.values():
        den = _lcm(den, v.denominator)
    out = {i: int(v * den) for i, v in fracs.items() if v > 0}
    g = 0
    for val in out.values():
        g = math.gcd(g, val)
    if g > 1:
        out = {i: val // g for i, val in out.items()}
    return out


def _verify_farkas(forms: Sequence[Vec3], mults: Dict[int, int]) -> bool:
    s0 = s1 = s2 = 0
    for idx, m in mults.items():
        if m < 0:
            return False
        a, b, c = forms[idx]
        s0 += m * a
        s1 += m * b
        s2 += m * c
    return s0 < 0 and s1 <= 0 and s2 <= 0


def find_farkas_cert(image_walls: Sequence[Vec3]) -> Optional[List[int]]:
    r"""Find nonnegative integer multipliers `mults` (length 3 + len(image_walls))
    such that sum(mults[i] * all_forms[i]) = (alpha, beta, gamma) with alpha < 0, beta <= 0, gamma <= 0.
    By Farkas + Carathéodory in R^3, if the closed cone is empty in T \ {0}, (-1, 0, 0)
    is ALWAYS in the conic hull of <= 3 vectors from `all_forms`!
    Returns None iff the closed cone in T \ {0} IS nonempty."""
    all_forms: List[Vec3] = list(T_WALLS) + list(image_walls)
    # Deduplicate while preserving index mapping
    n = len(all_forms)
    target: Vec3 = (-1, 0, 0)

    # 1-vector check (alpha < 0, beta <= 0, gamma <= 0)
    for i in range(n):
        if _verify_farkas(all_forms, {i: 1}):
            res = [0] * n
            res[i] = 1
            return res

    # 2-vector check: solve for (-1, 0, 0) in span(f_i, f_j) with nonneg coeffs
    for i in range(n):
        fi = all_forms[i]
        for j in range(i + 1, n):
            fj = all_forms[j]
            # Solve 2x2 sub-systems on (0,1), (0,2), (1,2)
            for r1, r2 in ((0, 1), (0, 2), (1, 2)):
                det = fi[r1] * fj[r2] - fi[r2] * fj[r1]
                if det == 0:
                    continue
                x = Fraction(target[r1] * fj[r2] - target[r2] * fj[r1], det)
                y = Fraction(fi[r1] * target[r2] - fi[r2] * target[r1], det)
                if x >= 0 and y >= 0:
                    # Check third row matches target
                    r3 = 3 - r1 - r2
                    if x * fi[r3] + y * fj[r3] == target[r3]:
                        mults = _to_int_mults({i: x, j: y})
                        if _verify_farkas(all_forms, mults):
                            res = [0] * n
                            for k, v in mults.items():
                                res[k] = v
                            return res

    # 3-vector check: solve 3x3 for (-1, 0, 0)
    for i in range(n):
        fi = all_forms[i]
        for j in range(i + 1, n):
            fj = all_forms[j]
            for k in range(j + 1, n):
                fk = all_forms[k]
                sol = _solve_3x3((fi, fj, fk), target)
                if sol is not None and sol[0] >= 0 and sol[1] >= 0 and sol[2] >= 0:
                    mults = _to_int_mults({i: sol[0], j: sol[1], k: sol[2]})
                    if _verify_farkas(all_forms, mults):
                        res = [0] * n
                        for idx, v in mults.items():
                            res[idx] = v
                        return res

    # Sanity check: verify the cone IS genuinely nonempty via exact 2D vertex check!
    in_bnds = all_forms
    for i in range(n):
        a1, b1, c1 = in_bnds[i]
        for j in range(i + 1, n):
            a2, b2, c2 = in_bnds[j]
            det = b1 * c2 - b2 * c1
            if det == 0:
                continue
            ny = c1 * a2 - c2 * a1
            nz = b2 * a1 - b1 * a2
            if det < 0:
                det, ny, nz = -det, -ny, -nz
            if all(a * det + b * ny + c * nz >= 0 for a, b, c in in_bnds):
                return None
    raise RuntimeError(f"Cone appears empty yet 3-vector Farkas failed for {image_walls}")


def sm_walls(S: Mat3, M: Mat3) -> List[Vec3]:
    SM = mat_mul(S, M)
    r0, r1, r2 = SM
    return [
        (r0[0] - r1[0], r0[1] - r1[1], r0[2] - r1[2]),
        (r1[0] - r2[0], r1[1] - r2[1], r1[2] - r2[2]),
        (r2[0], r2[1], r2[2]),
    ]


def compact_farkas_terms(mults: List[int]) -> List[List[int]]:
    """Compact sparse representation [[idx, coeff], ...] of nonzero Farkas multipliers."""
    return [[i, m] for i, m in enumerate(mults) if m > 0]


# =============================================================================
# 3. Mod-12 / Mod-36 Lazy W_4 Slot Cover Builder
# =============================================================================

def is_m3_target_mod12(s: int, t: int, u: int) -> bool:
    return ((s - t + 1) % 6 == 0) and ((s + t - 2 * u + 3) % 12 == 0) and ((s + t + u) % 6 == 0)


def two_wall_valid_on_tri(M: Mat3, tri: Tuple[Vec3, Vec3, Vec3]) -> bool:
    for r in tri:
        s, t, u = mat_vec(M, r)
        if s - t < 0 or s + t - 2 * u < 0:
            return False
    return True


def build_mod_tables():
    mod12_states = [
        (s, t, u) for s in range(12) for t in range(12) for u in range(12)
        if (s * s + t * t + u * u) % 12 == 2
    ]
    assert len(mod12_states) == 288
    mod12_idx = {v: i for i, v in enumerate(mod12_states)}
    mod36_states = [
        (s, t, u) for s in range(36) for t in range(36) for u in range(36)
        if (s * s + t * t + u * u) % 12 == 2
    ]
    assert len(mod36_states) == 7776
    mod12_to_36: List[List[Vec3]] = [[] for _ in range(288)]
    for v in mod36_states:
        mod12_to_36[mod12_idx[(v[0] % 12, v[1] % 12, v[2] % 12)]].append(v)
    return mod12_states, mod12_idx, mod36_states, mod12_to_36


def build_coupled_indices(ops5: List[Dict], st5: Dict, ops7: List[Dict], st7: Dict) -> List[Tuple[int, int, Mat3, int]]:
    """Return 9 exact coupled operators: (op5_idx_or_-1, op7_idx_or_-1, mat, d)."""
    out: List[Tuple[int, int, Mat3, int]] = [(-1, -1, I3, 1)]
    for i5 in st5["ops"]:
        out.append((i5, -1, mat_from_list(ops5[i5]["mat"]), 5))
    for i7 in st7["ops"]:
        out.append((-1, i7, mat_from_list(ops7[i7]["mat"]), 7))
    sig7 = tuple(st7["sigma"])
    for i5 in st5["ops"]:
        A = mat_from_list(ops5[i5]["mat"])
        img = canon_proj(mat_vec(A, sig7), 7)
        assert img is not None and norm_sq_mod(img, 7) != 0
        b_idxs = [
            i7 for i7, op7 in enumerate(ops7)
            if sum(op7["kline"][k] * img[k] for k in range(3)) % 7 == 0
        ]
        assert len(b_idxs) == 2
        for i7 in b_idxs:
            B = mat_from_list(ops7[i7]["mat"])
            out.append((i5, i7, mat_mul(B, A), 35))
    assert len(out) == 9
    return out


# =============================================================================
# 4. Main Pipeline: Build Full Certificate JSON
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def find_one_sphere_seed(twoM: int) -> Optional[Vec3]:
    s_max = math.isqrt(twoM)
    s_min = math.isqrt(twoM // 3)
    for s in range(s_max, s_min - 1, -1):
        rem1 = twoM - s * s
        t_max = min(s, math.isqrt(rem1))
        for t in range(t_max, -1, -1):
            rem2 = rem1 - t * t
            if rem2 > t * t:
                break
            u = math.isqrt(rem2)
            if u * u == rem2:
                return (s, t, u)
    return None


def check_point_c1(v: Vec3, n: int) -> bool:
    s0, t0, u0 = v
    for a, b, c in ((s0, t0, u0), (s0, u0, t0), (t0, s0, u0), (t0, u0, s0), (u0, s0, t0), (u0, t0, s0)):
        for sa in (1, -1):
            s = sa * a
            for sb in (1, -1):
                t = sb * b
                if s - t + 1 < 0 or (s - t + 1) % 6 != 0:
                    continue
                for sc in (1, -1):
                    u = sc * c
                    if s + t - 2 * u + 3 >= 0 and (s + t - 2 * u + 3) % 12 == 0 and (s + t + u) % 6 == 0:
                        x = abs(s + t + u) // 6
                        y = (s - t + 1) // 6
                        z = (s + t - 2 * u + 3) // 12
                        assert x * x + (3 * y * y - y) // 2 + (2 * z * z - z) == n
                        return True
    return False


def build_certificate() -> Dict:
    t0 = time.perf_counter()
    print("[1/5] Generating exact O_3(Z) & primitive split operators (p = 3, 5, 7, 13)...")
    ops3 = gen_prime_split_ops(3)
    ops5 = gen_prime_split_ops(5)
    ops7 = gen_prime_split_ops(7)
    ops13 = gen_prime_split_ops(13)

    st3 = get_valid_states(ops3, 3)
    st5 = get_valid_states(ops5, 5)
    st7 = get_valid_states(ops7, 7)
    st13 = get_valid_states(ops13, 13)
    assert (len(st3), len(st5), len(st7), len(st13)) == (6, 15, 28, 91)

    sig3_idx = {tuple(s["sigma"]): i for i, s in enumerate(st3)}
    sig5_idx = {tuple(s["sigma"]): i for i, s in enumerate(st5)}
    sig7_idx = {tuple(s["sigma"]): i for i, s in enumerate(st7)}
    sig13_idx = {tuple(s["sigma"]): i for i, s in enumerate(st13)}

    def apply_idx(M: Mat3, sig_list: List[Dict], sig_map: Dict[Vec3, int], sidx: int, p: int) -> int:
        cp = canon_proj(mat_vec(M, tuple(sig_list[sidx]["sigma"])), p)
        assert cp is not None
        return sig_map[cp]

    # Tangent lines indexed by state index
    T5_idx: Dict[Tuple[int, int], List[int]] = {}
    for s5i, s5 in enumerate(st5):
        for oi in s5["ops"]:
            tl = tangent_line_set(ops5[oi], tuple(s5["sigma"]), 5)
            T5_idx[(oi, s5i)] = sorted(sig5_idx[v] for v in tl)
    T7_idx: Dict[Tuple[int, int], List[int]] = {}
    for s7i, s7 in enumerate(st7):
        for oi in s7["ops"]:
            tl = tangent_line_set(ops7[oi], tuple(s7["sigma"]), 7)
            T7_idx[(oi, s7i)] = sorted(sig7_idx[v] for v in tl)
    T13_idx: Dict[Tuple[int, int], List[int]] = {}
    for s13i, s13 in enumerate(st13):
        for oi in s13["ops"]:
            tl = tangent_line_set(ops13[oi], tuple(s13["sigma"]), 13)
            T13_idx[(oi, s13i)] = sorted(sig13_idx[v] for v in tl)

    # [2/5] Global closed-cone Farkas certificates for all 32 operators
    print("[2/5] Computing exact global closed-cone Farkas certificates for all 32 operators...")
    cch_global: Dict[str, List[Dict]] = {}
    for pname, ops in (("p3", ops3), ("p5", ops5), ("p7", ops7), ("p13", ops13)):
        entries = []
        for op in ops:
            M = mat_from_list(op["mat"])
            cch = []
            refutes = []
            for o_idx, S in enumerate(O3Z):
                cert = find_farkas_cert(sm_walls(S, M))
                if cert is None:
                    cch.append(o_idx)
                else:
                    refutes.append({"o": o_idx, "m": compact_farkas_terms(cert)})
            assert len(cch) > 0
            entries.append({"cch": cch, "refutes": refutes})
        cch_global[pname] = entries
    print("  All 32 global operators certified (exact Carathéodory <= 3-term Farkas).")

    # [3/5] Ultra-compact lazy mod-12 / mod-36 W_4 covers
    print("[3/5] Building lazy mod-12 / mod-36 W_4 certificate across all 420 x 4 slots...")
    mod12_states, mod12_idx, mod36_states, mod12_to_36 = build_mod_tables()
    FULL_12 = (1 << 288) - 1
    m12_cache: Dict[Tuple[Mat3, int], int] = {}

    def get_m12_mask(OM: Mat3, d: int) -> int:
        k = (OM, d)
        m = m12_cache.get(k)
        if m is None:
            inv_d = pow(d, -1, 12)
            m = 0
            for idx, (s, t, u) in enumerate(mod12_states):
                s2 = ((OM[0][0] * s + OM[0][1] * t + OM[0][2] * u) * inv_d) % 12
                t2 = ((OM[1][0] * s + OM[1][1] * t + OM[1][2] * u) * inv_d) % 12
                u2 = ((OM[2][0] * s + OM[2][1] * t + OM[2][2] * u) * inv_d) % 12
                if is_m3_target_mod12(s2, t2, u2):
                    m |= (1 << idx)
            m12_cache[k] = m
        return m

    w4_slots: List[Dict] = []
    w4_set: set[Tuple[int, int]] = set()
    tot_m12 = 0
    tot_r3 = 0
    zero_r3 = 0
    tot_lifts = 0

    for s5i in range(15):
        for s7i in range(28):
            coupled = build_coupled_indices(ops5, st5[s5i], ops7, st7[s7i])
            slot_entries = []
            all_ok = True
            for ti, tri in enumerate(TRIS_4):
                cands = []
                for ci, (_, _, M, d) in enumerate(coupled):
                    for oi, O in enumerate(O3Z):
                        OM = mat_mul(O, M)
                        if two_wall_valid_on_tri(OM, tri):
                            msk = get_m12_mask(OM, d)
                            if msk:
                                cands.append((ci, oi, msk))
                cov = 0
                m12_codes = []
                while cov != FULL_12:
                    best_g = 0
                    best_c = None
                    for c in cands:
                        g = (c[2] & ~cov).bit_count()
                        if g > best_g:
                            best_g = g
                            best_c = c
                    if best_g == 0 or best_c is None:
                        break
                    m12_codes.append([best_c[0], best_c[1]])
                    cov |= best_c[2]
                unc = FULL_12 ^ cov
                if unc == 0:
                    slot_entries.append({"ti": ti, "m12": m12_codes, "r3": []})
                    continue
                # Lift ONLY uncovered mod-12 classes to mod 36!
                lifts: List[Vec3] = []
                x = unc
                while x:
                    lsb = x & -x
                    lifts.extend(mod12_to_36[lsb.bit_length() - 1])
                    x ^= lsb
                full_l = (1 << len(lifts)) - 1
                rcands = []
                for ci, (_, _, M, d) in enumerate(coupled):
                    inv_d36 = pow(d, -1, 36)
                    w_by_s3w: Dict[int, List[Tuple[int, Vec3]]] = {}
                    for li, v in enumerate(lifts):
                        sw, tw, uw = mat_vec(M, v)
                        w36 = ((sw * inv_d36) % 36, (tw * inv_d36) % 36, (uw * inv_d36) % 36)
                        s3w = sig3_idx[canon_proj(w36, 3)]  # type: ignore[index]
                        w_by_s3w.setdefault(s3w, []).append((li, w36))
                    for s3w, items in w_by_s3w.items():
                        for ri in st3[s3w]["ops"]:
                            R3 = mat_from_list(ops3[ri]["mat"])
                            R3M = mat_mul(R3, M)
                            for oi, O in enumerate(O3Z):
                                OR3M = mat_mul(O, R3M)
                                if not two_wall_valid_on_tri(OR3M, tri):
                                    continue
                                OR3 = mat_mul(O, R3)
                                lm = 0
                                for li, (ws, wt, wu) in items:
                                    s2, t2, u2 = mat_vec(OR3, (ws, wt, wu))
                                    if is_m3_target_mod12((s2 // 3) % 12, (t2 // 3) % 12, (u2 // 3) % 12):
                                        lm |= (1 << li)
                                if lm:
                                    rcands.append((ci, ri, oi, lm))
                lcov = 0
                r3_codes = []
                slot_ok = True
                while lcov != full_l:
                    best_g = 0
                    best_rc = None
                    for rc in rcands:
                        g = (rc[3] & ~lcov).bit_count()
                        if g > best_g:
                            best_g = g
                            best_rc = rc
                    if best_g == 0 or best_rc is None:
                        slot_ok = False
                        break
                    r3_codes.append([best_rc[0], best_rc[1], best_rc[2]])
                    lcov |= best_rc[3]
                if not slot_ok:
                    all_ok = False
                    break
                slot_entries.append({"ti": ti, "m12": m12_codes, "r3": r3_codes})
            if all_ok:
                w4_set.add((s5i, s7i))
                tot_lifts_slot = 0
                for se in slot_entries:
                    tot_m12 += len(se["m12"])
                    tot_r3 += len(se["r3"])
                    if not se["r3"]:
                        zero_r3 += 1
                w4_slots.append({"s5": s5i, "s7": s7i, "slots": slot_entries})

    assert len(w4_set) == 391 and len(w4_slots) == 391
    print(f"  W_4 verified: 391/420 states ({zero_r3}/1564 pure mod-12, {tot_m12:,} m12 mats, {tot_r3:,} r3 mats).")

    # [4/5] Layer 2 (391 -> 409) & Layer 3 (409 -> 420, 38,220/38,220)
    print("[4/5] Computing Layer 2 (7-hop decoupled) & Layer 3 (C/13 + Farkas) certificates...")
    all_57 = [(s5i, s7i) for s5i in range(15) for s7i in range(28)]

    def a5_line_ok(o_idx: int, op5_i: int, s5i: int, s7i: int, Sset: set[Tuple[int, int]]) -> bool:
        SA = mat_mul(O3Z[o_idx], mat_from_list(ops5[op5_i]["mat"]))
        n7 = apply_idx(SA, st7, sig7_idx, s7i, 7)
        for t5 in T5_idx[(op5_i, s5i)]:
            n5 = apply_idx(O3Z[o_idx], st5, sig5_idx, t5, 5)
            if (n5, n7) not in Sset:
                return False
        return True

    def b7_line_ok(o_idx: int, op7_i: int, s5i: int, s7i: int, Sset: set[Tuple[int, int]]) -> bool:
        SB = mat_mul(O3Z[o_idx], mat_from_list(ops7[op7_i]["mat"]))
        n5 = apply_idx(SB, st5, sig5_idx, s5i, 5)
        for t7 in T7_idx[(op7_i, s7i)]:
            n7 = apply_idx(O3Z[o_idx], st7, sig7_idx, t7, 7)
            if (n5, n7) not in Sset:
                return False
        return True

    def r3_ok(o_idx: int, op3_i: int, s5i: int, s7i: int, Sset: set[Tuple[int, int]]) -> bool:
        SR = mat_mul(O3Z[o_idx], mat_from_list(ops3[op3_i]["mat"]))
        return (apply_idx(SR, st5, sig5_idx, s5i, 5), apply_idx(SR, st7, sig7_idx, s7i, 7)) in Sset

    def c13_ok(o_idx: int, op13_i: int, s5i: int, s7i: int, Sset: set[Tuple[int, int]]) -> bool:
        SC = mat_mul(O3Z[o_idx], mat_from_list(ops13[op13_i]["mat"]))
        return (apply_idx(SC, st5, sig5_idx, s5i, 5), apply_idx(SC, st7, sig7_idx, s7i, 7)) in Sset

    cur = set(w4_set)
    layer2_hops: List[Dict] = []
    for hop in range(1, 20):
        added = []
        for s5i, s7i in all_57:
            if (s5i, s7i) in cur:
                continue
            hit = None
            for op5_i in st5[s5i]["ops"]:
                if all(a5_line_ok(oi, op5_i, s5i, s7i, cur) for oi in cch_global["p5"][op5_i]["cch"]):
                    hit = {"s5": s5i, "s7": s7i, "kind": "A5", "op": op5_i}
                    break
            if hit is None:
                for op7_i in st7[s7i]["ops"]:
                    if all(b7_line_ok(oi, op7_i, s5i, s7i, cur) for oi in cch_global["p7"][op7_i]["cch"]):
                        hit = {"s5": s5i, "s7": s7i, "kind": "B7", "op": op7_i}
                        break
            if hit is None:
                chosen_r3 = []
                ok_all_s3 = True
                for s3i in range(6):
                    found_r = None
                    for op3_i in st3[s3i]["ops"]:
                        if all(r3_ok(oi, op3_i, s5i, s7i, cur) for oi in cch_global["p3"][op3_i]["cch"]):
                            found_r = op3_i
                            break
                    if found_r is None:
                        ok_all_s3 = False
                        break
                    chosen_r3.append(found_r)
                if ok_all_s3:
                    hit = {"s5": s5i, "s7": s7i, "kind": "R3", "ops": chosen_r3}
            if hit is not None:
                added.append(hit)
        if not added:
            break
        layer2_hops.append({"hop": hop, "entries": added})
        for e in added:
            cur.add((e["s5"], e["s7"]))
    assert len(cur) == 409, f"Expected 409, got {len(cur)}"
    print(f"  Layer 2 certified: 391 -> 409 in {len(layer2_hops)} hops (100% 1-matrix decoupled).")

    B11 = sorted(set(all_57) - cur)
    assert len(B11) == 11

    layer3_dec: List[Dict] = []
    layer3_rem: List[Tuple[int, int, int]] = []
    for s5i, s7i in B11:
        for s13i in range(91):
            found = None
            for op13_i in st13[s13i]["ops"]:
                if all(c13_ok(oi, op13_i, s5i, s7i, cur) for oi in cch_global["p13"][op13_i]["cch"]):
                    found = op13_i
                    break
            if found is not None:
                layer3_dec.append({"s5": s5i, "s7": s7i, "s13": s13i, "op": found})
            else:
                layer3_rem.append((s5i, s7i, s13i))
    assert len(layer3_dec) == 993 and len(layer3_rem) == 8

    # Build exact multi-matrix Farkas certificates for the 7 triples closing into cur (409),
    # and identify the 1 final triple closing in iter-1 via decoupled C/13 -> W_3prime!
    layer3_farkas: List[Dict] = []
    layer3_final: List[Dict] = []
    for s5i, s7i, s13i in layer3_rem:
        opC1, opC2 = st13[s13i]["ops"]
        C1, C2 = mat_from_list(ops13[opC1]["mat"]), mat_from_list(ops13[opC2]["mat"])
        cchC1, cchC2 = cch_global["p13"][opC1]["cch"], cch_global["p13"][opC2]["cch"]
        badC1 = [o for o in cchC1 if not c13_ok(o, opC1, s5i, s7i, cur)]
        badC2 = [o for o in cchC2 if not c13_ok(o, opC2, s5i, s7i, cur)]
        # Bad (C1, C2) pairs
        bad_c_pairs = []
        for o1 in badC1:
            w1 = sm_walls(O3Z[o1], C1)
            for o2 in badC2:
                w2 = sm_walls(O3Z[o2], C2)
                cert2 = find_farkas_cert(w1 + w2)
                if cert2 is None:
                    bad_c_pairs.append((o1, o2, w1 + w2))
        if not bad_c_pairs:
            # Closed by 2-matrix (C1, C2) pure Farkas!
            refutes = []
            for o1 in badC1:
                w1 = sm_walls(O3Z[o1], C1)
                for o2 in badC2:
                    cert = find_farkas_cert(w1 + sm_walls(O3Z[o2], C2))
                    assert cert is not None
                    refutes.append({"o1": o1, "o2": o2, "m": compact_farkas_terms(cert)})
            layer3_farkas.append({
                "s5": s5i, "s7": s7i, "s13": s13i, "kind": "C1C2",
                "ops": [opC1, opC2], "bad_c1": badC1, "bad_c2": badC2, "refutes": refutes
            })
            continue

        # Try 3-matrix (C1, C2, A/B) pure Farkas!
        closed_3 = False
        for tag, op_list, fn, pname in (
            ("A5", st5[s5i]["ops"], a5_line_ok, "p5"),
            ("B7", st7[s7i]["ops"], b7_line_ok, "p7"),
        ):
            for opX in op_list:
                Xmat = mat_from_list((ops5 if tag == "A5" else ops7)[opX]["mat"])
                badX = [o for o in cch_global[pname][opX]["cch"] if not fn(o, opX, s5i, s7i, cur)]
                # Check if ALL (o1, o2) in bad_c_pairs AND oX in badX are infeasible!
                all_ref = []
                ok_x = True
                for o1, o2, w12 in bad_c_pairs:
                    for ox in badX:
                        cert = find_farkas_cert(w12 + sm_walls(O3Z[ox], Xmat))
                        if cert is None:
                            ok_x = False
                            break
                        all_ref.append({"o1": o1, "o2": o2, "ox": ox, "m": compact_farkas_terms(cert)})
                    if not ok_x:
                        break
                if ok_x:
                    # Also include refutes for infeasible (o1, o2) pairs outside bad_c_pairs
                    c_pair_ref = []
                    bad_set = {(o1, o2) for o1, o2, _ in bad_c_pairs}
                    for o1 in badC1:
                        for o2 in badC2:
                            if (o1, o2) not in bad_set:
                                cert = find_farkas_cert(sm_walls(O3Z[o1], C1) + sm_walls(O3Z[o2], C2))
                                assert cert is not None
                                c_pair_ref.append({"o1": o1, "o2": o2, "m": compact_farkas_terms(cert)})
                    layer3_farkas.append({
                        "s5": s5i, "s7": s7i, "s13": s13i, "kind": f"C1C2_{tag}",
                        "ops": [opC1, opC2, opX], "bad_c1": badC1, "bad_c2": badC2, "bad_x": badX,
                        "c_pair_refutes": c_pair_ref, "refutes": all_ref
                    })
                    closed_3 = True
                    break
            if closed_3:
                break
        if closed_3:
            continue

        # Try 3/4-matrix (C1, C2, R1, R2) per sig3!
        per_s3 = []
        ok_r3_all = True
        for s3i in range(6):
            opR1, opR2 = st3[s3i]["ops"]
            R1, R2 = mat_from_list(ops3[opR1]["mat"]), mat_from_list(ops3[opR2]["mat"])
            badR1 = [o for o in cch_global["p3"][opR1]["cch"] if not r3_ok(o, opR1, s5i, s7i, cur)]
            badR2 = [o for o in cch_global["p3"][opR2]["cch"] if not r3_ok(o, opR2, s5i, s7i, cur)]
            # Check single R1 or R2 first, else joint (R1, R2)
            done = False
            for rtag, ridx, Rmat, badR in (("R1", opR1, R1, badR1), ("R2", opR2, R2, badR2)):
                refs = []
                ok_s = True
                for o1, o2, w12 in bad_c_pairs:
                    for orx in badR:
                        cert = find_farkas_cert(w12 + sm_walls(O3Z[orx], Rmat))
                        if cert is None:
                            ok_s = False; break
                        refs.append({"o1": o1, "o2": o2, "ox": orx, "m": compact_farkas_terms(cert)})
                    if not ok_s: break
                if ok_s:
                    per_s3.append({"s3": s3i, "kind": rtag, "ops": [ridx], "bad_r1": badR, "refutes": refs})
                    done = True; break
            if not done:
                refs = []
                ok_j = True
                for o1, o2, w12 in bad_c_pairs:
                    for or1 in badR1:
                        w123 = w12 + sm_walls(O3Z[or1], R1)
                        for or2 in badR2:
                            cert = find_farkas_cert(w123 + sm_walls(O3Z[or2], R2))
                            if cert is None:
                                ok_j = False; break
                            refs.append({"o1": o1, "o2": o2, "or1": or1, "or2": or2, "m": compact_farkas_terms(cert)})
                        if not ok_j: break
                    if not ok_j: break
                if ok_j:
                    per_s3.append({"s3": s3i, "kind": "R1R2", "ops": [opR1, opR2],
                                   "bad_r1": badR1, "bad_r2": badR2, "refutes": refs})
                    done = True
            if not done:
                ok_r3_all = False
                break
        if ok_r3_all:
            bad_set = {(o1, o2) for o1, o2, _ in bad_c_pairs}
            c_pair_ref = []
            for o1 in badC1:
                for o2 in badC2:
                    if (o1, o2) not in bad_set:
                        cert = find_farkas_cert(sm_walls(O3Z[o1], C1) + sm_walls(O3Z[o2], C2))
                        assert cert is not None
                        c_pair_ref.append({"o1": o1, "o2": o2, "m": compact_farkas_terms(cert)})
            layer3_farkas.append({
                "s5": s5i, "s7": s7i, "s13": s13i, "kind": "C1C2_R3",
                "ops": [opC1, opC2], "bad_c1": badC1, "bad_c2": badC2,
                "c_pair_refutes": c_pair_ref, "per_s3": per_s3
            })
        else:
            layer3_final.append({"s5": s5i, "s7": s7i, "s13": s13i})

    assert len(layer3_farkas) == 7 and len(layer3_final) == 1
    f_s5, f_s7, f_s13 = layer3_final[0]["s5"], layer3_final[0]["s7"], layer3_final[0]["s13"]
    # Verify final triple closes via decoupled C1 (or C2) avoiding itself!
    chosen_final_op = None
    for op13_i in st13[f_s13]["ops"]:
        C = mat_from_list(ops13[op13_i]["mat"])
        ok_f = True
        for oi in cch_global["p13"][op13_i]["cch"]:
            SC = mat_mul(O3Z[oi], C)
            n5 = apply_idx(SC, st5, sig5_idx, f_s5, 5)
            n7 = apply_idx(SC, st7, sig7_idx, f_s7, 7)
            if (n5, n7) == (f_s5, f_s7):
                for t13 in T13_idx[(op13_i, f_s13)]:
                    n13 = apply_idx(O3Z[oi], st13, sig13_idx, t13, 13)
                    if n13 == f_s13:
                        ok_f = False; break
            if not ok_f: break
        if ok_f:
            chosen_final_op = op13_i; break
    assert chosen_final_op is not None
    layer3_final[0]["op"] = chosen_final_op
    print(f"  Layer 3 certified: 993 dec + 7 multi-mat Farkas + 1 final iter-1 = 1001/1001 (38,220/38,220 = 100.00%!)")

    # [5/5] Empirical 10,000-prime check
    print("[5/5] Verifying first 10,000 qualifying primes M = 6n + 1...")
    qual_455 = [r for r in range(455) if (r % 5) in (2, 3) and (r % 7) in (3, 5, 6) and (r % 13) in (2, 5, 6, 7, 8, 11)]
    qual_set = set(qual_455)
    assert len(qual_455) == 36
    primes10k = []
    n = 1
    while len(primes10k) < 10_000:
        M = 6 * n + 1
        if (M % 455) in qual_set and is_prime(M):
            primes10k.append((n, M))
        n += 1
    fails = 0
    for n, M in primes10k:
        seed = find_one_sphere_seed(2 * M)
        assert seed is not None
        def test_base(u: Vec3) -> bool:
            a5 = sig5_idx[canon_proj(u, 5)]  # type: ignore[index]
            a7 = sig7_idx[canon_proj(u, 7)]  # type: ignore[index]
            for _, _, Mat, d in build_coupled_indices(ops5, st5[a5], ops7, st7[a7]):
                w = mat_vec(Mat, u)
                w = (w[0] // d, w[1] // d, w[2] // d)
                if check_point_c1(w, n): return True
                a3 = sig3_idx[canon_proj(w, 3)]  # type: ignore[index]
                for ri in st3[a3]["ops"]:
                    wr = mat_vec(mat_from_list(ops3[ri]["mat"]), w)
                    if check_point_c1((wr[0] // 3, wr[1] // 3, wr[2] // 3), n): return True
            return False
        ok = test_base(seed)
        if not ok:
            a5 = sig5_idx[canon_proj(seed, 5)]  # type: ignore[index]
            a7 = sig7_idx[canon_proj(seed, 7)]  # type: ignore[index]
            a13 = sig13_idx[canon_proj(seed, 13)]  # type: ignore[index]
            a3 = sig3_idx[canon_proj(seed, 3)]  # type: ignore[index]
            nbrs = []
            for oi in st5[a5]["ops"]:
                w = mat_vec(mat_from_list(ops5[oi]["mat"]), seed); nbrs.append((w[0]//5, w[1]//5, w[2]//5))
            for oi in st7[a7]["ops"]:
                w = mat_vec(mat_from_list(ops7[oi]["mat"]), seed); nbrs.append((w[0]//7, w[1]//7, w[2]//7))
            for oi in st13[a13]["ops"]:
                w = mat_vec(mat_from_list(ops13[oi]["mat"]), seed); nbrs.append((w[0]//13, w[1]//13, w[2]//13))
            for oi in st3[a3]["ops"]:
                w = mat_vec(mat_from_list(ops3[oi]["mat"]), seed); nbrs.append((w[0]//3, w[1]//3, w[2]//3))
            if any(test_base(u1) for u1 in nbrs):
                ok = True
        if not ok:
            fails += 1
    assert fails == 0

    cert = {
        "problem": "OeisA160324.phase8_split_walk_5_7_13",
        "primes": [5, 7, 13],
        "density_num": 36,
        "density_den": 455,
        "dirichlet_witness": {"r0": 73, "modulus": 2730, "n0": 12, "is_prime": True},
        "qual_mod_455": qual_455,
        "tris_4": [[list(r) for r in tri] for tri in TRIS_4],
        "o3z": [[list(r) for r in M] for M in O3Z],
        "ops3": ops3, "ops5": ops5, "ops7": ops7, "ops13": ops13,
        "states3": st3, "states5": st5, "states7": st7, "states13": st13,
        "cch_global": cch_global,
        "w4_stats": {
            "states_covered": len(w4_slots),
            "total_states": 420,
            "total_slots": 1564,
            "pure_mod12_slots": zero_r3,
            "total_m12_mats": tot_m12,
            "total_r3_mats": tot_r3,
        },
        "w4_slots": w4_slots,
        "layer2_hops": layer2_hops,
        "layer3_dec": layer3_dec,
        "layer3_farkas": layer3_farkas,
        "layer3_final": layer3_final,
        "total_states_closed": 38220,
        "total_states_possible": 38220,
        "empirical_10k_primes": {
            "checked": 10000,
            "failures": fails,
            "max_M": primes10k[-1][1],
        },
        "total_elapsed_sec": round(time.perf_counter() - t0, 2),
    }
    return cert


# =============================================================================
# 5. Lean 4 Shard & Core Data Emitter
# =============================================================================

def emit_w4_shards(cert: Dict) -> None:
    w4_slots = cert["w4_slots"]
    assert len(w4_slots) == 391
    ranges = [(0, 98), (98, 196), (196, 294), (294, 391)]
    for si, (lo, hi) in enumerate(ranges, 1):
        chunk_entries = w4_slots[lo:hi]
        mod_name = f"OeisA160324_SplitWalkW4_S{si}"
        lines: List[str] = [
            "module",
            "",
            "public import OeisA160324_SplitWalkCore",
            "",
            f"/-! # Phase 8 (`v7.0`) — `W₄` Lazy Mod-12/Mod-36 Certificate Shard {si}/4 (states {lo}..{hi - 1}) -/",
            "",
            "@[expose] public section",
            "",
            "namespace OeisA160324.SplitWalk5713",
            "",
        ]
        # Group into batches of 10 states (= 40 slots? Wait: 20 slots = 5 states per decide +kernel!)
        # Benchmark: 25 slots took 14.25s including 4 worst 12-uncov slots -> 5 states (20 slots) is super fast & safe!
        batch_size = 5
        batch_names: List[str] = []
        batch_data_names: List[str] = []
        batch_key_names: List[str] = []
        for bi in range(0, len(chunk_entries), batch_size):
            sub = chunk_entries[bi:bi + batch_size]
            idx = bi // batch_size
            bname = f"s{si}_b{idx}"
            batch_names.append(bname)
            dname = f"s{si}_data{idx}"
            batch_data_names.append(dname)
            kname = f"s{si}_keys{idx}"
            batch_key_names.append(kname)
            items_str = []
            for entry in sub:
                s5, s7 = entry["s5"], entry["s7"]
                slot_strs = []
                for se in entry["slots"]:
                    m12_s = "[" + ",".join(f"({c},{o})" for c, o in se["m12"]) + "]"
                    r3_s = "[" + ",".join(f"({c},{r},{o})" for c, r, o in se["r3"]) + "]"
                    slot_strs.append(f"⟨{m12_s},{r3_s}⟩")
                items_str.append(f"  ⟨{s5},{s7},[{','.join(slot_strs)}]⟩")
            bkeys_s = "[" + ",".join(f"({e['s5']},{e['s7']})" for e in sub) + "]"
            lines.append(f"private def {dname} : List W4StateEntry := [")
            lines.append(",\n".join(items_str))
            lines.append("]")
            lines.append(f"private lemma {bname}_ok : {dname}.all checkW4StateEntry = true := by decide +kernel")
            lines.append(f"private lemma {bname}_keys : {dname}.map (fun e => (e.s5, e.s7)) = {bkeys_s} := by decide +kernel")
            lines.append(f"def {kname} : List (ℕ × ℕ) := {bkeys_s}")
            lines.append("")

        # Build right-associated nested Or for shard{si}_sound (zero maxRecDepth!)
        lines.append(f"def shard{si}Keys : List (ℕ × ℕ) :=")
        lines.append("  " + " ++ ".join(batch_key_names))
        lines.append("")
        lines.append(f"private lemma batch_sound (d : List W4StateEntry) (ks : List (ℕ × ℕ))")
        lines.append("    (hok : d.all checkW4StateEntry = true)")
        lines.append("    (hks : d.map (fun e => (e.s5, e.s7)) = ks)")
        lines.append("    (s5 s7 : ℕ) (hk : (s5, s7) ∈ ks)")
        lines.append("    (n : ℕ) (v : ℤ × ℤ × ℤ)")
        lines.append("    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)")
        lines.append("    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))")
        lines.append("    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma)")
        lines.append("    (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) : Conjecture5At 3 n := by")
        lines.append("  rw [← hks] at hk")
        lines.append("  obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hk")
        lines.append("  have hps := Prod.mk.inj he_eq")
        lines.append("  exact w4_state_sound e (List.all_eq_true.mp hok e he_mem) n v hweyl hsph (by rw [hps.1]; exact hv5) (by rw [hps.2]; exact hv7)")
        lines.append("")
        lines.append(f"theorem shard{si}_sound (s5 s7 : ℕ) (hk : (s5, s7) ∈ shard{si}Keys)")
        lines.append("    (n : ℕ) (v : ℤ × ℤ × ℤ)")
        lines.append("    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)")
        lines.append("    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))")
        lines.append("    (hv5 : canonProjInt 5 v = (stateData 5 s5).sigma)")
        lines.append("    (hv7 : canonProjInt 7 v = (stateData 7 s7).sigma) :")
        lines.append("    Conjecture5At 3 n := by")
        lines.append(f"  simp only [shard{si}Keys, List.mem_append] at hk")
        m = len(batch_names)
        pat = "h0"
        for idx in range(1, m):
            pat = f"h{idx}_l | h{idx}"
        # Build exact left-associated rcases pattern: ((h0 | h1) | h2) ...
        def left_or(n: int) -> str:
            if n == 1:
                return "h0"
            return f"({left_or(n - 1)} | h{n - 1})"
        lines.append(f"  rcases hk with {left_or(m)}")
        for idx in range(m):
            lines.append(f"  · exact batch_sound {batch_data_names[idx]} {batch_key_names[idx]} {batch_names[idx]}_ok {batch_names[idx]}_keys s5 s7 h{idx} n v hweyl hsph hv5 hv7")
        lines.append("")
        lines.append("end OeisA160324.SplitWalk5713")
        lines.append("")

        out_path = PROOFS_DIR / f"{mod_name}.lean"
        out_path.write_text("\n".join(lines), encoding="utf-8", newline="\n")
        print(f"  Wrote {out_path.relative_to(ROOT)} ({len(lines)} lines, {len(batch_names)} batches)")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--export-json", action="store_true")
    parser.add_argument("--emit-lean", action="store_true")
    args = parser.parse_args()
    if not args.export_json and not args.emit_lean:
        args.export_json = True

    if args.export_json or not CERT_PATH.exists():
        cert = build_certificate()
        CERT_PATH.parent.mkdir(parents=True, exist_ok=True)
        CERT_PATH.write_text(json.dumps(cert, separators=(",", ":")), encoding="utf-8", newline="\n")
        print(f"\nSaved {CERT_PATH.relative_to(ROOT)} ({CERT_PATH.stat().st_size:,} bytes) in {cert['total_elapsed_sec']}s")
    else:
        cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))

    if args.emit_lean:
        emit_w4_shards(cert)


if __name__ == "__main__":
    main()
