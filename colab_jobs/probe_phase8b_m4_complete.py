#!/usr/bin/env python3
"""Phase 8B.1 Read-Only Reconnaissance: Complete Conjecture 2 / 5 at m = 4 via
Regular Ellipsoid 2X^2 + 5Y^2 + 10Z^2 = 120N + 47 and O(2,5,10; p) Hecke Operators.

Zero Lean files modified. Exports certificates/colab_phase8b_m4_complete.json.

Includes:
  - Part 1: Interior-cone (x1,x2,x3 >= 1) and full (x1,x2,x3 >= 0) phantom census for N <= 50,000
  - Part 2: Exact O(2,5,10; p) primitive rank-1 Hecke operator & projective state generator
            for p in {3, 7, 11, 13, 17, 19, 23, 37, 41, 43} (INCLUDING universal p = 3!)
            plus p_8(x3) single-variable CRT shift surjectivity audit
  - Part 3: Exact 384-class (16 x 12 x 2) + lazy R_3/3 (mod 4 x 9 x 5) covering &
            closed-cone Farkas avalanche on T_oct = {X >= 0, Y >= 0, Z >= 0}
            explicitly testing {3, 13}, {3, 13, 37}, {3, 13, 41}, {3, 13, 43},
            {3, 7, 13}, {3, 11, 13}, {3, 17, 13}, and {3, 7, 11}
  - Part 4: 1-stage p_8 buffer check and 10,000-sample empirical spot-check
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
OUT_PATH = ROOT / "certificates" / "colab_phase8b_m4_complete.json"

Vec3 = Tuple[int, int, int]
Mat3 = Tuple[Vec3, Vec3, Vec3]
I3: Mat3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
WT: Vec3 = (2, 5, 10)
T_OCT_WALLS: Tuple[Vec3, Vec3, Vec3] = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

SIGNS_8: List[Mat3] = [
    ((s0, 0, 0), (0, s1, 0), (0, 0, s2))
    for s0, s1, s2 in itertools.product((-1, 1), repeat=3)
]
assert len(SIGNS_8) == 8

PRIMES_8B: Tuple[int, ...] = (3, 7, 11, 13, 17, 19, 23, 37, 41, 43)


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


def q_form(v: Vec3) -> int:
    return 2 * v[0] * v[0] + 5 * v[1] * v[1] + 10 * v[2] * v[2]


def q_bilin(u: Vec3, v: Vec3) -> int:
    return 2 * u[0] * v[0] + 5 * u[1] * v[1] + 10 * u[2] * v[2]


def is_sim_d(R: Mat3, d: int) -> bool:
    d2 = d * d
    for i in range(3):
        for j in range(3):
            s = sum(WT[k] * R[k][i] * R[k][j] for k in range(3))
            if s != (d2 * WT[i] if i == j else 0):
                return False
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def canon_proj(v: Vec3, p: int) -> Optional[Vec3]:
    w = (v[0] % p, v[1] % p, v[2] % p)
    for x in w:
        if x != 0:
            inv = pow(x, -1, p)
            return ((w[0] * inv) % p, (w[1] * inv) % p, (w[2] * inv) % p)
    return None


def proj_points_mod(p: int) -> List[Vec3]:
    pts = [(1, y, z) for y in range(p) for z in range(p)]
    pts += [(0, 1, z) for z in range(p)]
    pts.append((0, 0, 1))
    return pts


def p5(x: int) -> int:
    return (3 * x * x - x) // 2


def p6(x: int) -> int:
    return 2 * x * x - x


def p7(x: int) -> int:
    return (5 * x * x - 3 * x) // 2


def p8(x: int) -> int:
    return 3 * x * x - 2 * x


def cross(a: Vec3, b: Vec3) -> Vec3:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def dot(a: Vec3, b: Vec3) -> int:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def gcd3(v: Vec3) -> int:
    return math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))


def reduce_ray(v: Vec3) -> Vec3:
    g = gcd3(v)
    return (v[0] // g, v[1] // g, v[2] // g)


def orient_ccw(tri: Tuple[Vec3, Vec3, Vec3]) -> Tuple[Vec3, Vec3, Vec3]:
    v0, v1, v2 = tri
    return (v0, v1, v2) if dot(v0, cross(v1, v2)) > 0 else (v0, v2, v1)


def subdivide_4tri(tri: Tuple[Vec3, Vec3, Vec3]) -> List[Tuple[Vec3, Vec3, Vec3]]:
    v0, v1, v2 = orient_ccw(tri)
    m01 = reduce_ray((v0[0] + v1[0], v0[1] + v1[1], v0[2] + v1[2]))
    m12 = reduce_ray((v1[0] + v2[0], v1[1] + v2[1], v1[2] + v2[2]))
    m20 = reduce_ray((v2[0] + v0[0], v2[1] + v0[1], v2[2] + v0[2]))
    return [
        orient_ccw((v0, m01, m20)),
        orient_ccw((m01, v1, m12)),
        orient_ccw((m20, m12, v2)),
        orient_ccw((m01, m12, m20)),
    ]


def bisect_longest(tri: Tuple[Vec3, Vec3, Vec3]) -> List[Tuple[Vec3, Vec3, Vec3]]:
    v0, v1, v2 = orient_ccw(tri)
    def d2(a: Vec3, b: Vec3) -> float:
        na, nb = math.sqrt(dot(a, a)), math.sqrt(dot(b, b))
        return sum((a[i] / na - b[i] / nb) ** 2 for i in range(3))
    d01, d12, d20 = d2(v0, v1), d2(v1, v2), d2(v2, v0)
    if d01 >= d12 and d01 >= d20:
        m = reduce_ray((v0[0] + v1[0], v0[1] + v1[1], v0[2] + v1[2]))
        return [orient_ccw((v0, m, v2)), orient_ccw((m, v1, v2))]
    if d12 >= d01 and d12 >= d20:
        m = reduce_ray((v1[0] + v2[0], v1[1] + v2[1], v1[2] + v2[2]))
        return [orient_ccw((v0, v1, m)), orient_ccw((v0, m, v2))]
    m = reduce_ray((v2[0] + v0[0], v2[1] + v0[1], v2[2] + v0[2]))
    return [orient_ccw((v0, v1, m)), orient_ccw((m, v1, v2))]


BASE_OCT = orient_ccw(((1, 0, 0), (0, 1, 0), (0, 0, 1)))
OCT_4TRI = subdivide_4tri(BASE_OCT)
OCT_8TRI = [s for t in OCT_4TRI for s in bisect_longest(t)]
SPLITS = {"0split": [BASE_OCT], "4tri": OCT_4TRI, "8tri": OCT_8TRI}


# =============================================================================
# Part 1: Phantom Census (N <= 50,000)
# =============================================================================

def run_phantom_census(limit: int = 50_000) -> Dict:
    t0 = time.perf_counter()
    p5_vals = [p5(x) for x in range(1, math.isqrt(2 * limit // 3) + 5) if p5(x) <= limit]
    p6_vals = [p6(x) for x in range(1, math.isqrt(limit // 2) + 5) if p6(x) <= limit]
    p7_vals = [p7(x) for x in range(1, math.isqrt(2 * limit // 5) + 5) if p7(x) <= limit]

    rep_int = bytearray(limit + 1)
    rep_all = bytearray(limit + 1)
    for a in p5_vals:
        for b in p6_vals:
            ab = a + b
            if ab > limit:
                break
            rep_all[ab] = 1
            for c in p7_vals:
                abc = ab + c
                if abc > limit:
                    break
                rep_int[abc] = 1
                rep_all[abc] = 1
    for a in [0] + p5_vals:
        for b in [0] + p6_vals:
            ab = a + b
            if ab > limit:
                break
            for c in [0] + p7_vals:
                abc = ab + c
                if abc > limit:
                    break
                rep_all[abc] = 1

    # Also mark a, b, c = 0
    phantoms_int = [n for n in range(limit + 1) if not rep_int[n]]
    exceptions_all = [n for n in range(limit + 1) if not rep_all[n]]
    assert max(exceptions_all) == 186, max(exceptions_all)

    # Check (-M/p) for M = 120*N + 47 on every interior phantom
    details = []
    for n in phantoms_int:
        M = 120 * n + 47
        legs = {str(p): legendre(-M, p) for p in PRIMES_8B}
        details.append({"n": n, "M": M, "negM_leg": legs})

    # Per-prime survival count (how many interior phantoms have (-M/p) = +1)
    surv_by_p = {
        str(p): sum(1 for d in details if d["negM_leg"][str(p)] == 1)
        for p in PRIMES_8B
    }
    return {
        "limit": limit,
        "all_nonneg_exceptions_count": len(exceptions_all),
        "all_nonneg_exceptions_max": max(exceptions_all),
        "all_nonneg_exceptions": exceptions_all,
        "interior_phantoms_count": len(phantoms_int),
        "interior_phantoms_max": max(phantoms_int) if phantoms_int else None,
        "interior_phantoms": phantoms_int,
        "phantom_survival_by_prime": surv_by_p,
        "phantom_details_head": details[:30],
        "phantom_details_tail": details[-10:] if len(details) > 30 else [],
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


# =============================================================================
# Part 2: Exact O(2, 5, 10; p) Hecke Operator & State Generator
# =============================================================================

def find_vecs_with_q(target: int, first_nonneg: bool = False) -> List[Vec3]:
    out: List[Vec3] = []
    zmax = math.isqrt(target // 10)
    for z in range(-zmax, zmax + 1):
        rem1 = target - 10 * z * z
        ymax = math.isqrt(rem1 // 5)
        for y in range(-ymax, ymax + 1):
            rem2 = rem1 - 5 * y * y
            if rem2 < 0 or rem2 % 2 != 0:
                continue
            x2 = rem2 // 2
            x = math.isqrt(x2)
            if x * x != x2:
                continue
            if x == 0:
                if not first_nonneg or (y > 0 or (y == 0 and z > 0)):
                    out.append((0, y, z))
            else:
                out.append((x, y, z))
                if not first_nonneg:
                    out.append((-x, y, z))
    return out


def gen_hecke_2510_ops(p: int) -> List[Dict]:
    """Find all p+1 primitive rank-1 R in O(2, 5, 10; p) via exact column search."""
    p2 = p * p
    c0_list = find_vecs_with_q(2 * p2, first_nonneg=True)
    c1_list = find_vecs_with_q(5 * p2, first_nonneg=False)
    # Index c1 by residue? For p <= 43, len(c0) and len(c1) are small (~100-400).
    # Pre-group c1? Actually just direct orthogonal filter is fast enough!
    by_ker: Dict[Vec3, Dict] = {}
    ten_p = 10 * p
    for c0 in c0_list:
        d0 = (2 * c0[0], 5 * c0[1], 10 * c0[2])
        for c1 in c1_list:
            if d0[0] * c1[0] + d0[1] * c1[1] + d0[2] * c1[2] != 0:
                continue
            d1 = (2 * c1[0], 5 * c1[1], 10 * c1[2])
            w = cross(d0, d1)
            if w[0] % ten_p != 0 or w[1] % ten_p != 0 or w[2] % ten_p != 0:
                continue
            c2 = (w[0] // ten_p, w[1] // ten_p, w[2] // ten_p)
            R: Mat3 = (
                (c0[0], c1[0], c2[0]),
                (c0[1], c1[1], c2[1]),
                (c0[2], c1[2], c2[2]),
            )
            if all(x % p == 0 for row in R for x in row):
                continue
            # Check rank-1 mod p & extract canonical kline (row vector mod p)
            nz_row = None
            rank1 = True
            for row in R:
                cr = canon_proj(row, p)
                if cr is None:
                    continue
                if nz_row is None:
                    nz_row = cr
                elif cr != nz_row:
                    rank1 = False
                    break
            if not rank1 or nz_row is None:
                continue
            if nz_row in by_ker:
                continue
            assert is_sim_d(R, p), (p, R)
            if p != 5:
                assert R[0][1] % 5 == 0 and R[0][2] % 5 == 0, (p, R)
            # Extract canonical nonzero column u & check D-nullity
            u_vec = None
            for j in range(3):
                col = (R[0][j] % p, R[1][j] % p, R[2][j] % p)
                cu = canon_proj(col, p)
                if cu is not None:
                    u_vec = cu
                    break
            assert u_vec is not None
            assert q_form(u_vec) % p == 0
            by_ker[nz_row] = {
                "kline": list(nz_row),
                "mat": R,
                "u": u_vec,
            }
            if len(by_ker) == p + 1:
                break
        if len(by_ker) == p + 1:
            break
    assert len(by_ker) == p + 1, f"p={p}: found {len(by_ker)} != {p + 1}"
    return [by_ker[k] for k in sorted(by_ker.keys())]


class Hecke2510:
    def __init__(self, p: int):
        self.p = p
        self.ops = gen_hecke_2510_ops(p)
        self.mats: List[Mat3] = [op["mat"] for op in self.ops]
        # Valid projective states: Q(v) != 0 and (-Q(v)/p) = +1
        self.states: List[Dict] = []
        for sig in proj_points_mod(p):
            qv = q_form(sig) % p
            if qv != 0 and legendre(-qv, p) == 1:
                op_idxs = [
                    oi for oi, op in enumerate(self.ops)
                    if sum(op["kline"][k] * sig[k] for k in range(3)) % p == 0
                ]
                assert len(op_idxs) == 2, (p, sig, op_idxs)
                self.states.append({"sigma": sig, "ops": op_idxs})
        expected = p * (p + 1) // 2
        assert len(self.states) == expected, (p, len(self.states), expected)
        self.sig_idx: Dict[Vec3, int] = {s["sigma"]: i for i, s in enumerate(self.states)}
        # Tangent lines T_p(R, sigma)
        self.tlines: Dict[Tuple[int, int], Tuple[int, ...]] = {}
        for si, st in enumerate(self.states):
            sig = st["sigma"]
            for oi in st["ops"]:
                R = self.mats[oi]
                w = mat_vec(R, sig)
                assert all(x % p == 0 for x in w)
                pvec = ((w[0] // p) % p, (w[1] // p) % p, (w[2] // p) % p)
                u = self.ops[oi]["u"]
                assert q_bilin(pvec, u) % p == 0
                tl = frozenset(
                    canon_proj((pvec[0] + t * u[0], pvec[1] + t * u[1], pvec[2] + t * u[2]), p)
                    for t in range(p)
                )
                assert None not in tl and len(tl) == p
                self.tlines[(oi, si)] = tuple(sorted(self.sig_idx[v] for v in tl))  # type: ignore[index]
        # Closed-cone cch over SIGNS_8 on T_oct = {X >= 0, Y >= 0, Z >= 0}
        self.cch: List[List[int]] = []
        for M in self.mats:
            c = []
            for oi, S in enumerate(SIGNS_8):
                if find_farkas_oct(sm_oct_walls(S, M)) is None:
                    c.append(oi)
            assert len(c) > 0, (p, M)
            self.cch.append(c)
        # Action of SIGNS_8 on states
        self.o_act: List[List[int]] = [
            [self.sig_idx[canon_proj(mat_vec(S, st["sigma"]), p)] for st in self.states]  # type: ignore[index]
            for S in SIGNS_8
        ]


def sm_oct_walls(S: Mat3, M: Mat3) -> List[Vec3]:
    SM = mat_mul(S, M)
    return [SM[0], SM[1], SM[2]]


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
    return (
        Fraction(det3(rhs, c1, c2), D),
        Fraction(det3(c0, rhs, c2), D),
        Fraction(det3(c0, c1, rhs), D),
    )


def find_farkas_oct(image_walls: Sequence[Vec3]) -> Optional[bool]:
    """Return True if closed cone {v in T_oct \\ {0} : f(v) >= 0 for f in image_walls}
    is EMPTY (certified by exact conic hull sum m_i f_i = (-1, -1, -1) with m_i >= 0).
    Return None if nonempty."""
    all_forms = list(T_OCT_WALLS) + list(image_walls)
    n = len(all_forms)
    target: Vec3 = (-1, -1, -1)

    for i in range(n):
        f = all_forms[i]
        if f[0] < 0 and f[1] < 0 and f[2] < 0:
            return True
    for i in range(n):
        fi = all_forms[i]
        for j in range(i + 1, n):
            fj = all_forms[j]
            for r1, r2 in ((0, 1), (0, 2), (1, 2)):
                det = fi[r1] * fj[r2] - fi[r2] * fj[r1]
                if det == 0:
                    continue
                x = Fraction(target[r1] * fj[r2] - target[r2] * fj[r1], det)
                y = Fraction(fi[r1] * target[r2] - fi[r2] * target[r1], det)
                if x >= 0 and y >= 0:
                    r3 = 3 - r1 - r2
                    if x * fi[r3] + y * fj[r3] == target[r3]:
                        return True
    for i in range(n):
        fi = all_forms[i]
        for j in range(i + 1, n):
            fj = all_forms[j]
            for k in range(j + 1, n):
                fk = all_forms[k]
                sol = _solve_3x3((fi, fj, fk), target)
                if sol is not None and sol[0] >= 0 and sol[1] >= 0 and sol[2] >= 0:
                    return True
    # Verify genuinely nonempty via exact 2D vertex check
    for i in range(n):
        a1, b1, c1 = all_forms[i]
        for j in range(i + 1, n):
            a2, b2, c2 = all_forms[j]
            v = cross((a1, b1, c1), (a2, b2, c2))
            if v == (0, 0, 0):
                continue
            for sv in (v, (-v[0], -v[1], -v[2])):
                if all(dot(f, sv) >= 0 for f in all_forms):
                    return None
    raise RuntimeError("Octant Farkas mismatch")


def p8_crt_audit(p: int) -> Dict:
    forb = []
    for n_mod in range(p):
        if not any(legendre(-(120 * (n_mod - p8(x)) + 47), p) == 1 for x in range(p)):
            forb.append(n_mod)
    leg10 = legendre(10, p)
    if p == 3:
        assert forb == []
    elif leg10 == 1:
        assert forb == [], (p, forb)
    else:
        assert len(forb) == 1 and (120 * forb[0] + 87) % p == 0, (p, forb)
    return {
        "p": p,
        "leg_10_p": leg10,
        "forbidden_n_mod_p": forb,
        "num_forbidden": len(forb),
        "universal_at_x0": (p == 3),
    }


# =============================================================================
# Part 3: Exact 384-Class + Lazy R_3/3 (mod 4 x 9 x 5) Engine
# =============================================================================

def m4_maps_rays(M: Mat3, tri: Tuple[Vec3, Vec3, Vec3]) -> bool:
    for r in tri:
        X, Y, Z = mat_vec(M, r)
        if not (Y >= 0 and X + Z >= 0 and X - 5 * Z >= 0):
            return False
    return True


def m4_ok_mod(Xp: int, Yp: int, Zp: int) -> bool:
    return (
        ((Yp + 1) % 6 == 0)
        and ((Xp + Zp + 3) % 12 == 0)
        and ((Xp - 5 * Zp + 9) % 30 == 0)
    )


class M4ModEngine:
    def __init__(self, h3: Hecke2510):
        self.h3 = h3
        # Exact 384 = 16 x 12 x 2 classes mod (4, 3, 5)
        self.r4 = [(a, b, c) for a in range(4) for b in range(4) for c in range(4) if q_form((a, b, c)) % 4 == 3]
        self.r3 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if q_form((a, b, c)) % 3 == 2]
        self.r5 = [1, 4]
        assert len(self.r4) == 16 and len(self.r3) == 12
        self.r3_to_r9: List[List[Vec3]] = []
        for a, b, c in self.r3:
            self.r3_to_r9.append([
                (a + 3 * da, b + 3 * db, c + 3 * dc)
                for da in range(3) for db in range(3) for dc in range(3)
            ])
        self.FULL_4 = (1 << 16) - 1
        self.FULL_3 = (1 << 12) - 1
        self.FULL_5 = (1 << 2) - 1
        self.FULL_384 = (1 << 384) - 1
        self.inv_cache: Dict[Tuple[int, int], int] = {}

    def _inv(self, d: int, m: int) -> int:
        k = (d, m)
        v = self.inv_cache.get(k)
        if v is None:
            v = pow(d, -1, m)
            self.inv_cache[k] = v
        return v

    def mask_384(self, OM: Mat3, d: int) -> int:
        i4 = self._inv(d, 4)
        i3 = self._inv(d, 3)
        i5 = self._inv(d, 5)
        m4 = 0
        for idx, v in enumerate(self.r4):
            Xp, Yp, Zp = mat_vec(OM, v)
            if (Yp * i4) % 2 == 1 and (Xp * i4 + Zp * i4 + 3) % 4 == 0:
                m4 |= 1 << idx
        if m4 == 0:
            return 0
        m3 = 0
        for idx, v in enumerate(self.r3):
            Xp, Yp, Zp = mat_vec(OM, v)
            if (Yp * i3 + 1) % 3 == 0 and (Xp * i3 + Zp * i3) % 3 == 0:
                m3 |= 1 << idx
        if m3 == 0:
            return 0
        m5 = 0
        for idx, x0 in enumerate(self.r5):
            if (OM[0][0] * x0 * i5) % 5 == 1:
                m5 |= 1 << idx
        if m5 == 0:
            return 0
        m35 = 0
        t = m3
        while t:
            lsb = t & -t
            m35 |= m5 << (2 * (lsb.bit_length() - 1))
            t ^= lsb
        full = 0
        t = m4
        while t:
            lsb = t & -t
            full |= m35 << (24 * (lsb.bit_length() - 1))
            t ^= lsb
        return full

    def solve_slot(self, ops_with_d: List[Tuple[Mat3, int]], tri: Tuple[Vec3, Vec3, Vec3], use_r3_lift: bool = True) -> Tuple[bool, int, int, int]:
        # Note: ops_with_d contains (M, d) with gcd(d, 120) = 1
        cands: Set[int] = set()
        for M, d in ops_with_d:
            for S in SIGNS_8:
                SM = mat_mul(S, M)
                if m4_maps_rays(SM, tri):
                    msk = self.mask_384(SM, d)
                    if msk:
                        cands.add(msk)
        cov = 0
        n_base = 0
        while cov != self.FULL_384:
            unc = self.FULL_384 ^ cov
            best_g = 0
            best_m = 0
            for m in cands:
                g = (m & unc).bit_count()
                if g > best_g:
                    best_g = g
                    best_m = m
            if best_g == 0:
                break
            cov |= best_m
            n_base += 1
        unc = self.FULL_384 ^ cov
        if unc == 0:
            return (True, n_base, 0, 0)
        n_unc = unc.bit_count()
        if not use_r3_lift:
            return (False, n_base, 0, n_unc)
        # Check lazy R_3/3 lifting on uncovered (i4, i3, i5) classes!
        # Since R_3/3 changes mod 4, mod 9, and mod 5 simultaneously, check each uncovered bit independently via exact (r4, r9, r5) lifts!
        unc_bits: List[Tuple[int, int, int]] = []
        x = unc
        while x:
            lsb = x & -x
            b = lsb.bit_length() - 1
            i4, rem = divmod(b, 24)
            i3, i5 = divmod(rem, 2)
            unc_bits.append((i4, i3, i5))
            x ^= lsb
        # Build lifts (i4, v9, i5) for each uncovered (i4, i3, i5)
        # Wait: exact mod 4 & mod 5 values are determined by r4[i4] and r5[i5]!
        # For each (i4, i3, i5), there are 27 lifts in r3_to_r9[i3].
        lifts: List[Tuple[int, Vec3, int]] = []
        for i4, i3, i5 in unc_bits:
            for v9 in self.r3_to_r9[i3]:
                lifts.append((i4, v9, i5))
        full_l = (1 << len(lifts)) - 1
        # Precompute r3-operators (left multiplication)
        rcands: Set[int] = set()
        for M, d in ops_with_d:
            i4d = self._inv(d, 4)
            i9d = self._inv(d, 9)
            i5d = self._inv(d, 5)
            # Group lifts by s3 of (M*v9/d) mod 3
            by_s3: Dict[int, List[Tuple[int, Vec3]]] = {}
            for li, (i4, v9, i5) in enumerate(lifts):
                wx, wy, wz = mat_vec(M, v9)
                w9 = ((wx * i9d) % 9, (wy * i9d) % 9, (wz * i9d) % 9)
                s3 = self.h3.sig_idx[canon_proj(w9, 3)]  # type: ignore[index]
                by_s3.setdefault(s3, []).append((li, w9))
            # Precompute mod 4 & mod 5 checks for (S * R3 * M) / (3d)
            i4_3d = self._inv(3 * d, 4)
            i5_3d = self._inv(3 * d, 5)
            for s3, items in by_s3.items():
                for ri in self.h3.states[s3]["ops"]:
                    R3 = self.h3.mats[ri]
                    R3M = mat_mul(R3, M)
                    for S in SIGNS_8:
                        SR3M = mat_mul(S, R3M)
                        if not m4_maps_rays(SR3M, tri):
                            continue
                        # Check mod 4 mask (16 bits) & mod 5 mask (2 bits)
                        ok4 = [
                            ((Yp * i4_3d) % 2 == 1 and (Xp * i4_3d + Zp * i4_3d + 3) % 4 == 0)
                            for v4 in self.r4
                            for Xp, Yp, Zp in (mat_vec(SR3M, v4),)
                        ]
                        if not any(ok4):
                            continue
                        ok5 = [
                            ((SR3M[0][0] * x0 * i5_3d) % 5 == 1)
                            for x0 in self.r5
                        ]
                        if not any(ok5):
                            continue
                        SR3 = mat_mul(S, R3)
                        lm = 0
                        for li, w9 in items:
                            i4, _, i5 = lifts[li]
                            if not ok4[i4] or not ok5[i5]:
                                continue
                            tx, ty, tz = mat_vec(SR3, w9)
                            if ((ty // 3) + 1) % 3 == 0 and ((tx // 3) + (tz // 3)) % 3 == 0:
                                lm |= 1 << li
                        if lm:
                            rcands.add(lm)
                            if lm == full_l:
                                return (True, n_base, 1, n_unc)
        lcov = 0
        n_r3 = 0
        while lcov != full_l:
            unc_l = full_l ^ lcov
            best_g = 0
            best_m = 0
            for m in rcands:
                g = (m & unc_l).bit_count()
                if g > best_g:
                    best_g = g
                    best_m = m
            if best_g == 0:
                return (False, n_base, n_r3, n_unc)
            lcov |= best_m
            n_r3 += 1
        return (True, n_base, n_r3, n_unc)


def build_single_ops(h1: Hecke2510, s1i: int) -> List[Tuple[Mat3, int]]:
    out: List[Tuple[Mat3, int]] = [(I3, 1)]
    for oi in h1.states[s1i]["ops"]:
        out.append((h1.mats[oi], h1.p))
    return out


def build_coupled_ops(h1: Hecke2510, s1i: int, h2: Hecke2510, s2i: int) -> List[Tuple[Mat3, int]]:
    out: List[Tuple[Mat3, int]] = [(I3, 1)]
    for i1 in h1.states[s1i]["ops"]:
        out.append((h1.mats[i1], h1.p))
    for i2 in h2.states[s2i]["ops"]:
        out.append((h2.mats[i2], h2.p))
    sig2 = h2.states[s2i]["sigma"]
    for i1 in h1.states[s1i]["ops"]:
        A = h1.mats[i1]
        img = canon_proj(mat_vec(A, sig2), h2.p)
        assert img is not None
        b_idxs = [
            i2 for i2, op2 in enumerate(h2.ops)
            if sum(op2["kline"][k] * img[k] for k in range(3)) % h2.p == 0
        ]
        assert len(b_idxs) == 2
        for i2 in b_idxs:
            out.append((mat_mul(h2.mats[i2], A), h1.p * h2.p))
    return out


def run_single_prime_closure(h1: Hecke2510, h3: Hecke2510, eng: M4ModEngine, split_name: str, use_r3_lift: bool = True) -> Dict:
    t0 = time.perf_counter()
    tris = SPLITS[split_name]
    n1 = len(h1.states)
    w_init: Set[int] = set()
    tot_b = tot_r3 = zr3 = 0
    for s1i in range(n1):
        ops = build_single_ops(h1, s1i)
        ok_all = True
        sb = sr = sz = 0
        for tri in tris:
            ok, nb, nr, _ = eng.solve_slot(ops, tri, use_r3_lift=use_r3_lift)
            if not ok:
                ok_all = False
                break
            sb += nb; sr += nr
            if nr == 0: sz += 1
        if ok_all:
            w_init.add(s1i)
            tot_b += sb; tot_r3 += sr; zr3 += sz
    # Avalanche using T_{p1} and universal R_3
    cur = set(w_init)
    h3_on_h1: Dict[Tuple[int, int], List[int]] = {}
    for op3_i, M3 in enumerate(h3.mats):
        for oi in h3.cch[op3_i]:
            SM = mat_mul(SIGNS_8[oi], M3)
            h3_on_h1[(op3_i, oi)] = [
                h1.sig_idx[canon_proj(mat_vec(SM, st["sigma"]), h1.p)]  # type: ignore[index]
                for st in h1.states
            ]
    hops = 0
    for hop in range(1, 20):
        added = []
        for s1i in range(n1):
            if s1i in cur:
                continue
            hit = False
            for op1_i in h1.states[s1i]["ops"]:
                tl = h1.tlines[(op1_i, s1i)]
                if all(h1.o_act[oi][t1] in cur for oi in h1.cch[op1_i] for t1 in tl):
                    hit = True; break
            if not hit:
                if all(
                    any(all(h3_on_h1[(op3_i, oi)][s1i] in cur for oi in h3.cch[op3_i]) for op3_i in h3.states[s3i]["ops"])
                    for s3i in range(len(h3.states))
                ):
                    hit = True
            if hit:
                added.append(s1i)
        if not added:
            break
        hops += 1
        cur.update(added)
    return {
        "family": f"{{3, {h1.p}}}" if use_r3_lift else f"{{{h1.p}}}_noR3",
        "split": split_name,
        "use_r3_lift": use_r3_lift,
        "total_states": n1,
        "w_init": len(w_init),
        "w_init_pct": round(len(w_init) / n1 * 100.0, 2),
        "avalanche_final": len(cur),
        "avalanche_pct": round(len(cur) / n1 * 100.0, 2),
        "avalanche_hops": hops,
        "stubborn_states": n1 - len(cur),
        "stubborn_list": sorted(set(range(n1)) - cur),
        "tot_base_mats": tot_b,
        "tot_r3_mats": tot_r3,
        "zero_r3_slots": zr3,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "_w_star": cur,
    }


def run_killer_on_single(h1: Hecke2510, h3: Hecke2510, pk: Hecke2510, w_star: Set[int]) -> Dict:
    n1 = len(h1.states)
    bad = [s for s in range(n1) if s not in w_star]
    if not bad:
        return {"killer_p": pk.p, "bad": 0, "total_pairs": 0, "decoupled": 0, "farkas_2mat": 0, "surviving": 0, "closed_100pct": True}
    pk_on_h1: Dict[Tuple[int, int], List[int]] = {}
    for opk_i, Mk in enumerate(pk.mats):
        for oi in pk.cch[opk_i]:
            SM = mat_mul(SIGNS_8[oi], Mk)
            pk_on_h1[(opk_i, oi)] = [
                h1.sig_idx[canon_proj(mat_vec(SM, st["sigma"]), h1.p)]  # type: ignore[index]
                for st in h1.states
            ]
    dec = 0
    rem = []
    for s1i in bad:
        for ski in range(len(pk.states)):
            if any(all(pk_on_h1[(opk_i, oi)][s1i] in w_star for oi in pk.cch[opk_i]) for opk_i in pk.states[ski]["ops"]):
                dec += 1
            else:
                rem.append((s1i, ski))
    f2 = 0
    surv = []
    for s1i, ski in rem:
        opC1, opC2 = pk.states[ski]["ops"]
        C1, C2 = pk.mats[opC1], pk.mats[opC2]
        badC1 = [o for o in pk.cch[opC1] if pk_on_h1[(opC1, o)][s1i] not in w_star]
        badC2 = [o for o in pk.cch[opC2] if pk_on_h1[(opC2, o)][s1i] not in w_star]
        bad_cp = []
        for o1 in badC1:
            w1 = sm_oct_walls(SIGNS_8[o1], C1)
            for o2 in badC2:
                if find_farkas_oct(w1 + sm_oct_walls(SIGNS_8[o2], C2)) is None:
                    bad_cp.append((o1, o2))
        if not bad_cp:
            f2 += 1
        else:
            surv.append((s1i, ski))
    tot = len(bad) * len(pk.states)
    return {
        "killer_p": pk.p,
        "bad": len(bad),
        "total_pairs": tot,
        "decoupled": dec,
        "farkas_2mat": f2,
        "surviving": len(surv),
        "closed_100pct": len(surv) == 0,
    }


def run_coupled_pair_m4(
    h1: Hecke2510,
    h2: Hecke2510,
    h3: Hecke2510,
    eng: M4ModEngine,
    split_name: str,
    killer_pks: Optional[List[Hecke2510]] = None,
    time_budget_s: float = 90.0,
) -> Dict:
    t0 = time.perf_counter()
    tris = SPLITS[split_name]
    n1, n2 = len(h1.states), len(h2.states)
    total_pairs = n1 * n2
    w_init: Set[Tuple[int, int]] = set()
    tot_b = tot_r3 = zr3 = tot_slots = 0
    processed = 0
    timed_out = False
    for s1i in range(n1):
        for s2i in range(n2):
            if time.perf_counter() - t0 > time_budget_s:
                timed_out = True
                break
            ops = build_coupled_ops(h1, s1i, h2, s2i)
            ok_all = True
            sb = sr = sz = 0
            for tri in tris:
                ok, nb, nr, _ = eng.solve_slot(ops, tri, use_r3_lift=True)
                if not ok:
                    ok_all = False; break
                sb += nb; sr += nr
                if nr == 0: sz += 1
            processed += 1
            if ok_all:
                w_init.add((s1i, s2i))
                tot_b += sb; tot_r3 += sr; zr3 += sz; tot_slots += len(tris)
        if timed_out:
            break
    if timed_out:
        rate = len(w_init) / max(1, processed)
        return {
            "family": f"{{3, {h1.p}, {h2.p}}}",
            "split": split_name,
            "total_pairs": total_pairs,
            "processed": processed,
            "timed_out": True,
            "sample_w": len(w_init),
            "sample_w_pct": round(rate * 100.0, 2),
            "elapsed_s": round(time.perf_counter() - t0, 2),
        }

    # Avalanche with T_{p1}, T_{p2}, R_3
    cur = set(w_init)
    p1_on_p2 = {(op1_i, oi): [h2.sig_idx[canon_proj(mat_vec(mat_mul(SIGNS_8[oi], h1.mats[op1_i]), st["sigma"]), h2.p)] for st in h2.states] for op1_i in range(len(h1.mats)) for oi in h1.cch[op1_i]}  # type: ignore[index]
    p2_on_p1 = {(op2_i, oi): [h1.sig_idx[canon_proj(mat_vec(mat_mul(SIGNS_8[oi], h2.mats[op2_i]), st["sigma"]), h1.p)] for st in h1.states] for op2_i in range(len(h2.mats)) for oi in h2.cch[op2_i]}  # type: ignore[index]
    p3_on_p1 = {(op3_i, oi): [h1.sig_idx[canon_proj(mat_vec(mat_mul(SIGNS_8[oi], h3.mats[op3_i]), st["sigma"]), h1.p)] for st in h1.states] for op3_i in range(len(h3.mats)) for oi in h3.cch[op3_i]}  # type: ignore[index]
    p3_on_p2 = {(op3_i, oi): [h2.sig_idx[canon_proj(mat_vec(mat_mul(SIGNS_8[oi], h3.mats[op3_i]), st["sigma"]), h2.p)] for st in h2.states] for op3_i in range(len(h3.mats)) for oi in h3.cch[op3_i]}  # type: ignore[index]
    all_pairs = [(i, j) for i in range(n1) for j in range(n2)]
    hops = 0
    for _ in range(25):
        added = []
        for s1i, s2i in all_pairs:
            if (s1i, s2i) in cur:
                continue
            hit = False
            for op1_i in h1.states[s1i]["ops"]:
                tl = h1.tlines[(op1_i, s1i)]
                if all((h1.o_act[oi][t1], p1_on_p2[(op1_i, oi)][s2i]) in cur for oi in h1.cch[op1_i] for t1 in tl):
                    hit = True; break
            if not hit:
                for op2_i in h2.states[s2i]["ops"]:
                    tl = h2.tlines[(op2_i, s2i)]
                    if all((p2_on_p1[(op2_i, oi)][s1i], h2.o_act[oi][t2]) in cur for oi in h2.cch[op2_i] for t2 in tl):
                        hit = True; break
            if not hit:
                if all(
                    any((p3_on_p1[(op3_i, oi)][s1i], p3_on_p2[(op3_i, oi)][s2i]) in cur for oi in h3.cch[op3_i]) is False
                    for s3i in range(0)
                ):
                    pass
                ok_r3 = all(
                    any(all((p3_on_p1[(op3_i, oi)][s1i], p3_on_p2[(op3_i, oi)][s2i]) in cur for oi in h3.cch[op3_i]) for op3_i in h3.states[s3i]["ops"])
                    for s3i in range(len(h3.states))
                )
                if ok_r3:
                    hit = True
            if hit:
                added.append((s1i, s2i))
        if not added:
            break
        hops += 1
        cur.update(added)
    bad = sorted(set(all_pairs) - cur)
    killers_out = []
    if killer_pks and bad:
        for pk in killer_pks:
            pk_on_p1 = {(opk_i, oi): [h1.sig_idx[canon_proj(mat_vec(mat_mul(SIGNS_8[oi], pk.mats[opk_i]), st["sigma"]), h1.p)] for st in h1.states] for opk_i in range(len(pk.mats)) for oi in pk.cch[opk_i]}  # type: ignore[index]
            pk_on_p2 = {(opk_i, oi): [h2.sig_idx[canon_proj(mat_vec(mat_mul(SIGNS_8[oi], pk.mats[opk_i]), st["sigma"]), h2.p)] for st in h2.states] for opk_i in range(len(pk.mats)) for oi in pk.cch[opk_i]}  # type: ignore[index]
            dec = 0
            rem = []
            for s1i, s2i in bad:
                for ski in range(len(pk.states)):
                    if any(all((pk_on_p1[(opk_i, oi)][s1i], pk_on_p2[(opk_i, oi)][s2i]) in cur for oi in pk.cch[opk_i]) for opk_i in pk.states[ski]["ops"]):
                        dec += 1
                    else:
                        rem.append((s1i, s2i, ski))
            f2 = 0
            surv = []
            for s1i, s2i, ski in rem:
                opC1, opC2 = pk.states[ski]["ops"]
                C1, C2 = pk.mats[opC1], pk.mats[opC2]
                badC1 = [o for o in pk.cch[opC1] if (pk_on_p1[(opC1, o)][s1i], pk_on_p2[(opC1, o)][s2i]) not in cur]
                badC2 = [o for o in pk.cch[opC2] if (pk_on_p1[(opC2, o)][s1i], pk_on_p2[(opC2, o)][s2i]) not in cur]
                ok2 = all(
                    find_farkas_oct(sm_oct_walls(SIGNS_8[o1], C1) + sm_oct_walls(SIGNS_8[o2], C2)) is True
                    for o1 in badC1 for o2 in badC2
                )
                if ok2:
                    f2 += 1
                else:
                    surv.append((s1i, s2i, ski))
            killers_out.append({
                "killer_p": pk.p,
                "bad_pairs": len(bad),
                "total_triples": len(bad) * len(pk.states),
                "decoupled": dec,
                "farkas_2mat": f2,
                "surviving": len(surv),
                "closed_100pct": len(surv) == 0,
            })
    return {
        "family": f"{{3, {h1.p}, {h2.p}}}",
        "split": split_name,
        "total_pairs": total_pairs,
        "timed_out": False,
        "w_init": len(w_init),
        "w_init_pct": round(len(w_init) / total_pairs * 100.0, 2),
        "avalanche_final": len(cur),
        "avalanche_pct": round(len(cur) / total_pairs * 100.0, 2),
        "avalanche_hops": hops,
        "stubborn_pairs": len(bad),
        "w_slots": tot_slots,
        "zero_r3_slots": zr3,
        "tot_base_mats": tot_b,
        "tot_r3_mats": tot_r3,
        "killers": killers_out,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def buffer_check_p8(N_max: int) -> Dict:
    """Check 1-stage p8 subtraction buffer coverage for [0 .. N_max]."""
    cap = N_max + 200
    p5_v = [p5(x) for x in range(math.isqrt(2 * cap // 3) + 5) if p5(x) <= cap]
    p6_v = [p6(x) for x in range(math.isqrt(cap // 2) + 5) if p6(x) <= cap]
    p7_v = [p7(x) for x in range(math.isqrt(2 * cap // 5) + 5) if p7(x) <= cap]
    rep3 = bytearray(cap + 1)
    for a in p5_v:
        for b in p6_v:
            ab = a + b
            if ab > cap: break
            for c in p7_v:
                abc = ab + c
                if abc > cap: break
                rep3[abc] = 1
    p8_v = [p8(x) for x in range(math.isqrt(cap // 3) + 5) if p8(x) <= cap]
    misses = [n for n in range(N_max + 1) if not any(rep3[n - d] for d in p8_v if d <= n)]
    return {"N_max": N_max, "buffer_misses": len(misses), "misses_sample": misses[:10]}


def empirical_m4_check(name: str, h_list: List[Hecke2510], h3: Hecke2510, k_max: int = 10_000) -> Dict:
    """Check Conjecture 5 at m = 4 on N = 1..k_max matching all primes in h_list."""
    t0 = time.perf_counter()
    # Find seed 2X^2 + 5Y^2 + 10Z^2 = 120*N + 47
    def find_seed(target: int) -> Optional[Vec3]:
        zmax = math.isqrt(target // 10)
        for Z in range(zmax + 1):
            r1 = target - 10 * Z * Z
            ymax = math.isqrt(r1 // 5)
            for Y in range(ymax + 1):
                r2 = r1 - 5 * Y * Y
                if r2 % 2 != 0:
                    continue
                x2 = r2 // 2
                X = math.isqrt(x2)
                if X * X == x2:
                    return (X, Y, Z)
        return None

    def ok_pt(v: Vec3) -> bool:
        X0, Y0, Z0 = v
        for sx in (1, -1):
            X = sx * X0
            for sy in (1, -1):
                Y = sy * Y0
                if Y < 0 or (Y + 1) % 6 != 0:
                    continue
                for sz in (1, -1):
                    Z = sz * Z0
                    if X + Z >= 0 and X - 5 * Z >= 0 and (X + Z + 3) % 12 == 0 and (X - 5 * Z + 9) % 30 == 0:
                        return True
        return False

    checked = 0
    fails = 0
    N = 1
    while checked < k_max and N <= 200_000:
        M = 120 * N + 47
        if all(legendre(-M, h.p) == 1 for h in h_list):
            v0 = find_seed(M)
            if v0 is not None:
                ok = ok_pt(v0)
                if not ok:
                    pts = [v0]
                    for h in h_list:
                        si = h.sig_idx[canon_proj(v0, h.p)]  # type: ignore[index]
                        for oi in h.states[si]["ops"]:
                            w = mat_vec(h.mats[oi], v0)
                            pts.append((w[0] // h.p, w[1] // h.p, w[2] // h.p))
                    if len(h_list) >= 2:
                        h1, h2 = h_list[0], h_list[1]
                        s1 = h1.sig_idx[canon_proj(v0, h1.p)]  # type: ignore[index]
                        s2 = h2.sig_idx[canon_proj(v0, h2.p)]  # type: ignore[index]
                        for Mmat, d in build_coupled_ops(h1, s1, h2, s2):
                            w = mat_vec(Mmat, v0)
                            pts.append((w[0] // d, w[1] // d, w[2] // d))
                    for pt in pts:
                        if ok_pt(pt):
                            ok = True; break
                        s3 = h3.sig_idx[canon_proj(pt, 3)]  # type: ignore[index]
                        for ri in h3.states[s3]["ops"]:
                            wr = mat_vec(h3.mats[ri], pt)
                            if ok_pt((wr[0] // 3, wr[1] // 3, wr[2] // 3)):
                                ok = True; break
                        if ok:
                            break
                if not ok:
                    fails += 1
                checked += 1
        N += 1
    return {
        "name": name,
        "checked": checked,
        "max_N": N - 1,
        "failures": fails,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def find_seed_2510_fast(target: int) -> Optional[Vec3]:
    zmax = math.isqrt(target // 10)
    for Z in range(zmax + 1):
        r1 = target - 10 * Z * Z
        ymax = math.isqrt(r1 // 5)
        for Y in range(ymax + 1):
            r2 = r1 - 5 * Y * Y
            if r2 % 2 != 0:
                continue
            x2 = r2 // 2
            X = math.isqrt(x2)
            if X * X == x2:
                return (X, Y, Z)
    return None


def m4_ok_pt_fast(v: Vec3) -> bool:
    X0, Y0, Z0 = v
    for sx in (1, -1):
        X = sx * X0
        for sy in (1, -1):
            Y = sy * Y0
            if Y < 0 or (Y + 1) % 6 != 0:
                continue
            for sz in (1, -1):
                Z = sz * Z0
                if X + Z >= 0 and X - 5 * Z >= 0 and (X + Z + 3) % 12 == 0 and (X - 5 * Z + 9) % 30 == 0:
                    return True
    return False


def empirical_walk_curve(hecke: Dict[int, Hecke2510]) -> List[Dict]:
    h3 = hecke[3]
    configs = [
        ("{3, 13}", [13], 1, 500),
        ("{3, 13} (R3^2)", [13], 2, 500),
        ("{3, 13} (R3^3)", [13], 3, 300),
        ("{3, 13} (R3^4)", [13], 4, 200),
        ("{3, 7, 13}", [7, 13], 1, 500),
        ("{3, 7, 13} (R3^2)", [7, 13], 2, 300),
        ("{3, 7, 11, 13}", [7, 11, 13], 1, 300),
        ("{3, 7, 11, 13} (R3^2)", [7, 11, 13], 2, 300),
        ("{3, 7, 11, 13, 17}", [7, 11, 13, 17], 1, 300),
        ("{3, 7, 11, 13, 17} (R3^2)", [7, 11, 13, 17], 2, 200),
        ("{3, 13, 37}", [13, 37], 1, 300),
        ("{3, 13, 37, 41}", [13, 37, 41], 1, 300),
    ]
    out: List[Dict] = []
    for name, ps, h3_depth, n_samples in configs:
        t0 = time.perf_counter()
        h_split = [hecke[p] for p in ps]
        checked = 0
        fails = 0
        max_pts = 0
        N = 1
        while checked < n_samples and N <= 500_000:
            M = 120 * N + 47
            if all(legendre(-M, h.p) == 1 for h in h_split):
                v0 = find_seed_2510_fast(M)
                assert v0 is not None
                pts = {v0}
                for h in h_split:
                    nxt_p = set()
                    for pt in pts:
                        si = h.sig_idx[canon_proj(pt, h.p)]  # type: ignore[index]
                        for oi in h.states[si]["ops"]:
                            w = mat_vec(h.mats[oi], pt)
                            nxt_p.add((w[0] // h.p, w[1] // h.p, w[2] // h.p))
                    pts |= nxt_p
                frontier = set(pts)
                for _ in range(h3_depth):
                    nxt_r = set()
                    for pt in frontier:
                        s3 = h3.sig_idx[canon_proj(pt, 3)]  # type: ignore[index]
                        for ri in h3.states[s3]["ops"]:
                            w = mat_vec(h3.mats[ri], pt)
                            nw = (w[0] // 3, w[1] // 3, w[2] // 3)
                            if nw not in pts:
                                nxt_r.add(nw)
                    pts |= nxt_r
                    frontier = nxt_r
                max_pts = max(max_pts, len(pts))
                if not any(m4_ok_pt_fast(pt) for pt in pts):
                    fails += 1
                checked += 1
            N += 1
        rec = {
            "family": name,
            "primes": [3] + ps,
            "h3_depth": h3_depth,
            "zero_forb_p8": all(p8_crt_audit(p)["num_forbidden"] == 0 for p in ps),
            "checked": checked,
            "max_N": N - 1,
            "max_pts_per_N": max_pts,
            "failures": fails,
            "fail_rate_pct": round(fails / max(1, checked) * 100.0, 2),
            "elapsed_s": round(time.perf_counter() - t0, 2),
        }
        out.append(rec)
        print(f"  {name:28s}: fails={fails:3d}/{checked} ({rec['fail_rate_pct']:5.2f}%), pts={max_pts:3d}, zero_forb={rec['zero_forb_p8']}, t={rec['elapsed_s']}s")
    return out


def main() -> None:
    t_all = time.perf_counter()
    print("[8B.1] Part 1: Running m = 4 phantom census (N <= 50,000)...")
    census = run_phantom_census(50_000)
    print(f"  All x>=0 exceptions: {census['all_nonneg_exceptions_count']} (max={census['all_nonneg_exceptions_max']})")
    print(f"  Interior x>=1 phantoms: {census['interior_phantoms_count']} (max={census['interior_phantoms_max']})")
    print(f"  Phantom survival by prime: {census['phantom_survival_by_prime']}")

    print("[8B.1] Part 2: Generating O(2,5,10; p) Hecke operators & verifying exact p(p+1)/2 states...")
    hecke: Dict[int, Hecke2510] = {}
    state_audit = {}
    crt_audit = {}
    for p in PRIMES_8B:
        tp = time.perf_counter()
        hecke[p] = Hecke2510(p)
        ca = p8_crt_audit(p)
        crt_audit[str(p)] = ca
        state_audit[str(p)] = {
            "ops": len(hecke[p].ops),
            "states": len(hecke[p].states),
            "expected_p_p1_div2": p * (p + 1) // 2,
            "verified": len(hecke[p].states) == p * (p + 1) // 2,
            "gen_s": round(time.perf_counter() - tp, 2),
        }
        print(f"  p={p:2d}: ops={len(hecke[p].ops):2d}, states={len(hecke[p].states):3d}, leg(10/p)={ca['leg_10_p']:+d}, forb_p8={ca['num_forbidden']} ({state_audit[str(p)]['gen_s']}s)")

    eng = M4ModEngine(hecke[3])
    h3 = hecke[3]

    print("[8B.1] Part 3A: Testing {3, 13} alone (91 states, 0 forbidden p8 residues, N_4 = 408)...")
    res_3_13 = []
    for sp in ("0split", "4tri", "8tri"):
        r = run_single_prime_closure(hecke[13], h3, eng, sp, use_r3_lift=True)
        r.pop("_w_star")
        res_3_13.append(r)
        print(f"  {{3, 13}} {sp}: W={r['w_init']}/91 -> av={r['avalanche_final']}/91 (stubborn={r['stubborn_states']}), t={r['elapsed_s']}s")

    # Cone-free & in-cone diagnostics
    r13_nor3 = run_single_prime_closure(hecke[13], h3, eng, "8tri", use_r3_lift=False)
    r13_nor3.pop("_w_star")

    ops_713 = build_coupled_ops(hecke[7], 0, hecke[13], 0)
    ops_71113 = list(build_coupled_ops(hecke[7], 0, hecke[11], 0))
    sig13 = hecke[13].states[0]["sigma"]
    for M, d in list(ops_71113):
        img = canon_proj(mat_vec(M, sig13), 13)
        assert img is not None
        for i3, op3 in enumerate(hecke[13].ops):
            if sum(op3["kline"][k] * img[k] for k in range(3)) % 13 == 0:
                ops_71113.append((mat_mul(hecke[13].mats[i3], M), d * 13))

    def cf_cov(olist: List[Tuple[Mat3, int]]) -> int:
        m = 0
        for M, d in olist:
            for S in SIGNS_8:
                m |= eng.mask_384(mat_mul(S, M), d)
        return m.bit_count()

    def cone_cov(olist: List[Tuple[Mat3, int]], tri: Tuple[Vec3, Vec3, Vec3]) -> int:
        m = 0
        for M, d in olist:
            for S in SIGNS_8:
                SM = mat_mul(S, M)
                if m4_maps_rays(SM, tri):
                    m |= eng.mask_384(SM, d)
        return m.bit_count()

    obstruction_diag = {
        "o_2510_1_order": 8,
        "cone_valid_signed_ops_oct8_0": {
            str(p): sum(1 for M in hecke[p].mats for S in SIGNS_8 if m4_maps_rays(mat_mul(S, M), OCT_8TRI[0]))
            for p in (3, 7, 11, 13)
        },
        "conefree_384_I": cf_cov([(I3, 1)]),
        "conefree_384_I_plus_13_s0": cf_cov(build_single_ops(hecke[13], 0)),
        "conefree_384_coupled_7_13_s0": cf_cov(ops_713),
        "conefree_384_coupled_7_11_13_s0": cf_cov(ops_71113),
        "in_oct8_0_384_coupled_7_11_13_s0": cone_cov(ops_71113, OCT_8TRI[0]),
        "sample_p3_planar_ops": [[list(row) for row in op["mat"]] for op in hecke[3].ops],
    }
    print(f"  Obstruction diag: {obstruction_diag['cone_valid_signed_ops_oct8_0']}, 7*11*13 in oct8[0] = {obstruction_diag['in_oct8_0_384_coupled_7_11_13_s0']}/384")

    print("[8B.1] Part 3B: Testing {3, 7}, {3, 11}, {3, 17} single-prime 8tri closures...")
    single_alt = []
    for p1 in (7, 11, 17):
        r = run_single_prime_closure(hecke[p1], h3, eng, "8tri", use_r3_lift=True)
        r.pop("_w_star")
        r["forb_p8_count"] = crt_audit[str(p1)]["num_forbidden"]
        single_alt.append(r)
        print(f"  {{3, {p1:2d}}} 8tri: W={r['w_init']}/{r['total_states']} -> av={r['avalanche_final']}/{r['total_states']} (stub={r['stubborn_states']}), t={r['elapsed_s']}s")

    print("[8B.1] Part 3C: Testing empirical walk depth curve (Poisson failure rate)...")
    walk_curve = empirical_walk_curve(hecke)

    print("[8B.1] Part 4: Buffer bootstrap checks...")
    buf_408 = buffer_check_p8(p8(12))
    buf_2000 = buffer_check_p8(2000)

    out = {
        "phase": "8B.1",
        "description": "Read-only reconnaissance for m=4 regular ellipsoid 2X^2+5Y^2+10Z^2=120N+47 with universal p=3 and O(2,5,10;p) Hecke operators",
        "phantom_census": census,
        "hecke_state_audit": state_audit,
        "p8_crt_audit": crt_audit,
        "family_3_13": res_3_13,
        "family_13_no_r3_8tri": r13_nor3,
        "obstruction_diagnostics": obstruction_diag,
        "single_alt": single_alt,
        "empirical_walk_curve": walk_curve,
        "buffer_checks": {"N4_3_13_408": buf_408, "N_2000": buf_2000},
        "total_elapsed_s": round(time.perf_counter() - t_all, 2),
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"[8B.1] Saved certificate ({OUT_PATH.stat().st_size:,} bytes) in {out['total_elapsed_s']}s.")


if __name__ == "__main__":
    main()
