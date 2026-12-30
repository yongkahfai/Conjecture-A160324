#!/usr/bin/env python3
"""Phase 8A.1 Read-Only Reconnaissance: Expanding Conjecture 1 Split-Prime Walk.

Reuses exact stdlib algorithms from colab_jobs/gen_phase8_split_walk_5713.py.
Zero Lean files modified. Exports certificates/phase8a_split_expand_recon.json.

Benchmarks (strictly mod 36, ZERO mod 25/49/108/169):
  - Baseline: {5, 7, 13} (36/455 = 7.912%, 1/8 = 12.500% of primes 6n+1)
  - Candidate B: {5, 11, 13} ({5, 11} base, 990 states, killer p=13)
  - Route A1: {5, 13} cap ({7} U {11} U {17}) ({5, 13} base, 1,365 states)
  - Route A2: {13, 17} ({13, 17} base, 13,923 states; budgeted + strided sample if needed)
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import gen_phase8_split_walk_5713 as base  # noqa: E402

ROOT = SCRIPT_DIR.parent
OUT_PATH = ROOT / "certificates" / "phase8a_split_expand_recon.json"

Mat3 = base.Mat3
Vec3 = base.Vec3
I3 = base.I3
O3Z = base.O3Z

TRIS_0: Tuple[Tuple[Vec3, Vec3, Vec3], ...] = (
    ((1, 0, 0), (1, 1, 0), (1, 1, 1)),
)
TRIS_2: Tuple[Tuple[Vec3, Vec3, Vec3], ...] = (
    ((1, 0, 0), (2, 1, 0), (1, 1, 1)),
    ((2, 1, 0), (1, 1, 0), (1, 1, 1)),
)
TRIS_4: Tuple[Tuple[Vec3, Vec3, Vec3], ...] = base.TRIS_4

SPLITS: Dict[str, Tuple[Tuple[Vec3, Vec3, Vec3], ...]] = {
    "0split": TRIS_0,
    "2split": TRIS_2,
    "4tri": TRIS_4,
}


def verify_cone_partitions() -> None:
    def cross(a: Vec3, b: Vec3) -> Vec3:
        return (
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        )

    def dot(a: Vec3, b: Vec3) -> int:
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    for sname, tris in SPLITS.items():
        nlists = []
        for v0, v1, v2 in tris:
            det = dot(v0, cross(v1, v2))
            if det < 0:
                v1, v2 = v2, v1
                det = -det
            assert det > 0, (sname, v0, v1, v2)
            nlists.append([cross(v1, v2), cross(v2, v0), cross(v0, v1)])
        for s in range(1, 13):
            for t in range(0, s + 1):
                for u in range(0, t + 1):
                    v = (s, t, u)
                    assert any(all(dot(n, v) >= 0 for n in ns) for ns in nlists), (sname, v)


def split_residues(p: int) -> List[int]:
    """Residues M mod p with (-2M / p) = +1 (for M = 6n+1)."""
    out = []
    for r in range(1, p):
        if base.legendre(-2 * r, p) == 1:
            out.append(r)
    assert len(out) == (p - 1) // 2
    return out


def compute_exact_densities() -> Dict:
    res = {p: set(split_residues(p)) for p in (5, 7, 11, 13, 17)}

    def density_for(mod_p: int, pred) -> Tuple[Fraction, Fraction]:
        """Return (N-density over all residues mod m, prime-(6n+1)-density over coprime residues mod m)."""
        ok_n = sum(1 for r in range(mod_p) if pred(r))
        ok_p = sum(1 for r in range(mod_p) if math.gcd(r, mod_p) == 1 and pred(r))
        phi = math.prod(p - 1 for p in _prime_factors(mod_p))
        return Fraction(ok_n, mod_p), Fraction(ok_p, phi)

    def _prime_factors(m: int) -> List[int]:
        ps = []
        for p in (5, 7, 11, 13, 17):
            if m % p == 0:
                ps.append(p)
        return ps

    def fmt(name: str, m: int, pred) -> Dict:
        nd, pd = density_for(m, pred)
        return {
            "name": name,
            "modulus": m,
            "qualifying_classes": nd.numerator,
            "n_density_frac": f"{nd.numerator}/{nd.denominator}",
            "n_density_pct": round(float(nd) * 100.0, 4),
            "prime_density_frac": f"{pd.numerator}/{pd.denominator}",
            "prime_density_pct": round(float(pd) * 100.0, 4),
        }

    p5713 = lambda r: (r % 5 in res[5]) and (r % 7 in res[7]) and (r % 13 in res[13])
    p51113 = lambda r: (r % 5 in res[5]) and (r % 11 in res[11]) and (r % 13 in res[13])
    pA1 = lambda r: (r % 5 in res[5]) and (r % 13 in res[13]) and (
        (r % 7 in res[7]) or (r % 11 in res[11]) or (r % 17 in res[17])
    )
    pA2 = lambda r: (r % 13 in res[13]) and (r % 17 in res[17])
    p5713_u_51113 = lambda r: p5713(r) or p51113(r)
    p5713_u_A2 = lambda r: p5713(r) or pA2(r)

    d_base = fmt("{5, 7, 13}", 5 * 7 * 13, p5713)
    d_51113 = fmt("{5, 11, 13}", 5 * 11 * 13, p51113)
    d_u1 = fmt("{5, 7, 13} U {5, 11, 13}", 5 * 7 * 11 * 13, p5713_u_51113)
    d_A1 = fmt("Route A1: {5, 13} n ({7} U {11} U {17})", 5 * 7 * 11 * 13 * 17, pA1)
    d_A2 = fmt("Route A2: {13, 17}", 13 * 17, pA2)
    d_uA2 = fmt("{5, 7, 13} U {13, 17}", 5 * 7 * 13 * 17, p5713_u_A2)

    assert d_base["n_density_frac"] == "36/455"
    assert d_base["prime_density_frac"] == "1/8"
    assert d_A1["n_density_frac"] == "13116/85085"
    assert d_A1["prime_density_frac"] == "7/32"
    assert d_uA2["n_density_frac"] == "2004/7735"
    assert d_uA2["prime_density_frac"] == "5/16"

    return {
        "split_residues": {str(p): sorted(res[p]) for p in (5, 7, 11, 13, 17)},
        "families": {
            "baseline_5_7_13": d_base,
            "cand_5_11_13": d_51113,
            "union_5_7_13_and_5_11_13": d_u1,
            "route_A1": d_A1,
            "route_A2_alone": d_A2,
            "route_A2_union_baseline": d_uA2,
        },
    }


class PrimeData:
    def __init__(self, p: int):
        self.p = p
        self.ops = base.gen_prime_split_ops(p)
        assert len(self.ops) == p + 1, (p, len(self.ops))
        self.states = base.get_valid_states(self.ops, p)
        expected = p * (p + 1) // 2
        assert len(self.states) == expected, (p, len(self.states), expected)
        self.sig_idx: Dict[Vec3, int] = {tuple(s["sigma"]): i for i, s in enumerate(self.states)}
        self.mats: List[Mat3] = [base.mat_from_list(op["mat"]) for op in self.ops]
        # Tangent lines by (op_idx, state_idx) -> tuple of state indices
        self.tlines: Dict[Tuple[int, int], Tuple[int, ...]] = {}
        for si, st in enumerate(self.states):
            sig = tuple(st["sigma"])
            for oi in st["ops"]:
                tl = base.tangent_line_set(self.ops[oi], sig, p)
                assert len(tl) == p
                self.tlines[(oi, si)] = tuple(sorted(self.sig_idx[v] for v in tl))
        # Global closed-cone o_idx lists (exact Farkas)
        self.cch: List[List[int]] = []
        for M in self.mats:
            c = []
            for oi, S in enumerate(O3Z):
                if base.find_farkas_cert(base.sm_walls(S, M)) is None:
                    c.append(oi)
            assert len(c) > 0
            self.cch.append(c)
        # Precompute action of O3Z[oi] on state indices
        self.o_act: List[List[int]] = []
        for O in O3Z:
            row = []
            for st in self.states:
                cp = base.canon_proj(base.mat_vec(O, tuple(st["sigma"])), p)
                assert cp is not None
                row.append(self.sig_idx[cp])
            self.o_act.append(row)


def build_coupled_pair(pd1: PrimeData, s1i: int, pd2: PrimeData, s2i: int) -> List[Tuple[Mat3, int]]:
    p1, p2 = pd1.p, pd2.p
    st1, st2 = pd1.states[s1i], pd2.states[s2i]
    sig2 = tuple(st2["sigma"])
    out: List[Tuple[Mat3, int]] = [(I3, 1)]
    for i1 in st1["ops"]:
        out.append((pd1.mats[i1], p1))
    for i2 in st2["ops"]:
        out.append((pd2.mats[i2], p2))
    for i1 in st1["ops"]:
        A = pd1.mats[i1]
        img = base.canon_proj(base.mat_vec(A, sig2), p2)
        assert img is not None and base.norm_sq_mod(img, p2) != 0
        b_idxs = [
            i2 for i2, op2 in enumerate(pd2.ops)
            if sum(op2["kline"][k] * img[k] for k in range(3)) % p2 == 0
        ]
        assert len(b_idxs) == 2
        for i2 in b_idxs:
            out.append((base.mat_mul(pd2.mats[i2], A), p1 * p2))
    assert len(out) == 9
    return out


class Mod36Engine:
    def __init__(self, pd3: PrimeData):
        self.pd3 = pd3
        self.mod12_states, self.mod12_idx, self.mod36_states, self.mod12_to_36 = base.build_mod_tables()
        self.FULL_12 = (1 << 288) - 1
        self.m12_cache: Dict[Tuple[Mat3, int], int] = {}
        self.om_valid_cache: Dict[Tuple[Mat3, Tuple[Vec3, Vec3, Vec3]], bool] = {}
        self.inv_d12: Dict[int, int] = {}
        self.inv_d36: Dict[int, int] = {}
        # Precompute O3Z * R3 integer matrices & mod-36 versions
        self.or3_mats: List[List[Mat3]] = [
            [base.mat_mul(O, R3) for O in O3Z] for R3 in pd3.mats
        ]
        # Precompute for every v36 (index 0..7775) -> s3w lookup is fast on demand
        self.lift_valid_r3: Dict[Tuple[int, int, int], List[int]] = {}
        # Precompute mod-12 action mask for each (M_mod12, d_mod12)
        self.m12_mod_cache: Dict[Tuple[Tuple[int, ...], int], int] = {}
        # Precompute which (o3z_idx, tri) are valid for a fixed M? We cache by (OM, tri).

    def _inv12(self, d: int) -> int:
        v = self.inv_d12.get(d)
        if v is None:
            v = pow(d, -1, 12)
            self.inv_d12[d] = v
        return v

    def _inv36(self, d: int) -> int:
        v = self.inv_d36.get(d)
        if v is None:
            v = pow(d, -1, 36)
            self.inv_d36[d] = v
        return v

    def get_m12_mask(self, OM: Mat3, d: int) -> int:
        inv_d = self._inv12(d)
        key = (
            tuple((x * inv_d) % 12 for row in OM for x in row),
            0,
        )
        m = self.m12_mod_cache.get(key)
        if m is not None:
            return m
        a00, a01, a02, a10, a11, a12, a20, a21, a22 = key[0]
        m = 0
        for idx, (s, t, u) in enumerate(self.mod12_states):
            s2 = (a00 * s + a01 * t + a02 * u) % 12
            t2 = (a10 * s + a11 * t + a12 * u) % 12
            u2 = (a20 * s + a21 * t + a22 * u) % 12
            if ((s2 - t2 + 1) % 6 == 0) and ((s2 + t2 - 2 * u2 + 3) % 12 == 0) and ((s2 + t2 + u2) % 6 == 0):
                m |= 1 << idx
        self.m12_mod_cache[key] = m
        return m

    def solve_slot(
        self,
        coupled: List[Tuple[Mat3, int]],
        tri: Tuple[Vec3, Vec3, Vec3],
        do_r3_lift: bool = True,
        max_unc_lift: int = 48,
    ) -> Tuple[bool, int, int, int]:
        """Return (ok, n_m12_mats, n_r3_mats, n_unc_m12_before_r3)."""
        cands: List[int] = []
        for M, d in coupled:
            for O in O3Z:
                OM = base.mat_mul(O, M)
                if base.two_wall_valid_on_tri(OM, tri):
                    msk = self.get_m12_mask(OM, d)
                    if msk:
                        cands.append(msk)
        # Deduplicate masks
        uniq = list(set(cands))
        cov = 0
        n_m12 = 0
        while cov != self.FULL_12:
            best_g = 0
            best_m = 0
            unc_now = self.FULL_12 ^ cov
            for m in uniq:
                g = (m & unc_now).bit_count()
                if g > best_g:
                    best_g = g
                    best_m = m
            if best_g == 0:
                break
            cov |= best_m
            n_m12 += 1
        unc = self.FULL_12 ^ cov
        if unc == 0:
            return (True, n_m12, 0, 0)
        n_unc = unc.bit_count()
        if not do_r3_lift or n_unc > max_unc_lift:
            return (False, n_m12, 0, n_unc)
        # Lift uncovered mod-12 classes to mod 36
        lifts: List[Vec3] = []
        x = unc
        while x:
            lsb = x & -x
            lifts.extend(self.mod12_to_36[lsb.bit_length() - 1])
            x ^= lsb
        full_l = (1 << len(lifts)) - 1
        lcov = 0
        rcands_set: Set[int] = set()
        for M, d in coupled:
            inv_d36 = self._inv36(d)
            w_by_s3: Dict[int, List[Tuple[int, Vec3]]] = {}
            for li, v in enumerate(lifts):
                sw, tw, uw = base.mat_vec(M, v)
                w36 = ((sw * inv_d36) % 36, (tw * inv_d36) % 36, (uw * inv_d36) % 36)
                cp = base.canon_proj(w36, 3)
                s3w = self.pd3.sig_idx[cp]  # type: ignore[index]
                w_by_s3.setdefault(s3w, []).append((li, w36))
            for s3w, items in w_by_s3.items():
                for ri in self.pd3.states[s3w]["ops"]:
                    R3 = self.pd3.mats[ri]
                    R3M = base.mat_mul(R3, M)
                    or3_list = self.or3_mats[ri]
                    for oi, O in enumerate(O3Z):
                        # Fast check: two-wall valid on tri
                        r0 = O[0]; r1 = O[1]; r2 = O[2]
                        ok_tri = True
                        for rx, ry, rz in tri:
                            # Apply R3M to r -> then O
                            tx = R3M[0][0] * rx + R3M[0][1] * ry + R3M[0][2] * rz
                            ty = R3M[1][0] * rx + R3M[1][1] * ry + R3M[1][2] * rz
                            tz = R3M[2][0] * rx + R3M[2][1] * ry + R3M[2][2] * rz
                            sx = r0[0] * tx + r0[1] * ty + r0[2] * tz
                            sy = r1[0] * tx + r1[1] * ty + r1[2] * tz
                            sz = r2[0] * tx + r2[1] * ty + r2[2] * tz
                            if sx - sy < 0 or sx + sy - 2 * sz < 0:
                                ok_tri = False
                                break
                        if not ok_tri:
                            continue
                        OR3 = or3_list[oi]
                        a00, a01, a02 = OR3[0]
                        a10, a11, a12 = OR3[1]
                        a20, a21, a22 = OR3[2]
                        lm = 0
                        for li, (ws, wt, wu) in items:
                            s2 = ((a00 * ws + a01 * wt + a02 * wu) // 3) % 12
                            t2 = ((a10 * ws + a11 * wt + a12 * wu) // 3) % 12
                            u2 = ((a20 * ws + a21 * wt + a22 * wu) // 3) % 12
                            if ((s2 - t2 + 1) % 6 == 0) and ((s2 + t2 - 2 * u2 + 3) % 12 == 0) and ((s2 + t2 + u2) % 6 == 0):
                                lm |= 1 << li
                        if lm:
                            rcands_set.add(lm)
                            if lm == full_l:
                                return (True, n_m12, 1, n_unc)
        rcands = list(rcands_set)
        n_r3 = 0
        while lcov != full_l:
            best_g = 0
            best_m = 0
            unc_l = full_l ^ lcov
            for m in rcands:
                g = (m & unc_l).bit_count()
                if g > best_g:
                    best_g = g
                    best_m = m
            if best_g == 0:
                return (False, n_m12, n_r3, n_unc)
            lcov |= best_m
            n_r3 += 1
        return (True, n_m12, n_r3, n_unc)


def run_avalanche(
    pd1: PrimeData,
    pd2: PrimeData,
    pd3: PrimeData,
    w_init: Set[Tuple[int, int]],
) -> Tuple[Set[Tuple[int, int]], List[Dict]]:
    """Run decoupled closed-cone Farkas avalanche using {T_{p1}, T_{p2}, R_3}."""
    n1, n2 = len(pd1.states), len(pd2.states)
    all_pairs = [(i, j) for i in range(n1) for j in range(n2)]
    cur = set(w_init)
    hops: List[Dict] = []

    # Precompute action of O3Z[oi] * pd1.ops[op1_i] on pd2 states, and vice versa
    p1_on_p2: Dict[Tuple[int, int], List[int]] = {}
    for op1_i, M1 in enumerate(pd1.mats):
        for oi in pd1.cch[op1_i]:
            SM = base.mat_mul(O3Z[oi], M1)
            row = []
            for st in pd2.states:
                cp = base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd2.p)
                assert cp is not None
                row.append(pd2.sig_idx[cp])
            p1_on_p2[(op1_i, oi)] = row

    p2_on_p1: Dict[Tuple[int, int], List[int]] = {}
    for op2_i, M2 in enumerate(pd2.mats):
        for oi in pd2.cch[op2_i]:
            SM = base.mat_mul(O3Z[oi], M2)
            row = []
            for st in pd1.states:
                cp = base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd1.p)
                assert cp is not None
                row.append(pd1.sig_idx[cp])
            p2_on_p1[(op2_i, oi)] = row

    p3_on_p1: Dict[Tuple[int, int], List[int]] = {}
    p3_on_p2: Dict[Tuple[int, int], List[int]] = {}
    for op3_i, M3 in enumerate(pd3.mats):
        for oi in pd3.cch[op3_i]:
            SM = base.mat_mul(O3Z[oi], M3)
            p3_on_p1[(op3_i, oi)] = [
                pd1.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd1.p)]  # type: ignore[index]
                for st in pd1.states
            ]
            p3_on_p2[(op3_i, oi)] = [
                pd2.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd2.p)]  # type: ignore[index]
                for st in pd2.states
            ]

    for hop in range(1, 30):
        added = []
        counts = {"A1": 0, "A2": 0, "R3": 0}
        for s1i, s2i in all_pairs:
            if (s1i, s2i) in cur:
                continue
            hit = None
            for op1_i in pd1.states[s1i]["ops"]:
                tl = pd1.tlines[(op1_i, s1i)]
                ok = True
                for oi in pd1.cch[op1_i]:
                    n2_img = p1_on_p2[(op1_i, oi)][s2i]
                    oact = pd1.o_act[oi]
                    for t1 in tl:
                        if (oact[t1], n2_img) not in cur:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    hit = "A1"
                    break
            if hit is None:
                for op2_i in pd2.states[s2i]["ops"]:
                    tl = pd2.tlines[(op2_i, s2i)]
                    ok = True
                    for oi in pd2.cch[op2_i]:
                        n1_img = p2_on_p1[(op2_i, oi)][s1i]
                        oact = pd2.o_act[oi]
                        for t2 in tl:
                            if (n1_img, oact[t2]) not in cur:
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        hit = "A2"
                        break
            if hit is None:
                ok_all_s3 = True
                for s3i in range(len(pd3.states)):
                    found_r = False
                    for op3_i in pd3.states[s3i]["ops"]:
                        ok_r = True
                        for oi in pd3.cch[op3_i]:
                            if (p3_on_p1[(op3_i, oi)][s1i], p3_on_p2[(op3_i, oi)][s2i]) not in cur:
                                ok_r = False
                                break
                        if ok_r:
                            found_r = True
                            break
                    if not found_r:
                        ok_all_s3 = False
                        break
                if ok_all_s3:
                    hit = "R3"
            if hit is not None:
                added.append((s1i, s2i))
                counts[hit] += 1
        if not added:
            break
        cur.update(added)
        hops.append({"hop": hop, "added": len(added), "total": len(cur), **counts})
    return cur, hops


def test_killer_escape(
    pd1: PrimeData,
    pd2: PrimeData,
    pd3: PrimeData,
    pk: PrimeData,
    w_star: Set[Tuple[int, int]],
    bad_pairs: List[Tuple[int, int]],
    use_farkas_fallback: bool = True,
) -> Dict:
    """Test killer prime pk closing all (s1, s2) in bad_pairs x pk.states."""
    if not bad_pairs:
        return {"killer_p": pk.p, "bad_pairs": 0, "total_triples": 0, "decoupled": 0, "farkas_2mat": 0, "farkas_3mat": 0, "farkas_r3": 0, "iter1_fixed_pt": 0, "surviving": 0, "closed_100pct": True}

    pk_on_p1: Dict[Tuple[int, int], List[int]] = {}
    pk_on_p2: Dict[Tuple[int, int], List[int]] = {}
    for opk_i, Mk in enumerate(pk.mats):
        for oi in pk.cch[opk_i]:
            SM = base.mat_mul(O3Z[oi], Mk)
            pk_on_p1[(opk_i, oi)] = [
                pd1.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd1.p)]  # type: ignore[index]
                for st in pd1.states
            ]
            pk_on_p2[(opk_i, oi)] = [
                pd2.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd2.p)]  # type: ignore[index]
                for st in pd2.states
            ]

    def ck_ok(oi: int, opk_i: int, s1i: int, s2i: int) -> bool:
        return (pk_on_p1[(opk_i, oi)][s1i], pk_on_p2[(opk_i, oi)][s2i]) in w_star

    dec_cnt = 0
    rem: List[Tuple[int, int, int]] = []
    for s1i, s2i in bad_pairs:
        for ski in range(len(pk.states)):
            found = any(
                all(ck_ok(oi, opk_i, s1i, s2i) for oi in pk.cch[opk_i])
                for opk_i in pk.states[ski]["ops"]
            )
            if found:
                dec_cnt += 1
            else:
                rem.append((s1i, s2i, ski))

    f2_cnt = 0
    f3_cnt = 0
    fr3_cnt = 0
    farkas_skipped = False
    surv: List[Tuple[int, int, int]] = []
    if use_farkas_fallback and rem and len(bad_pairs) <= 25 and len(rem) <= 40:
        # Precompute p1/p2/p3 action on (p1, p2) only for bad_pairs
        p1_on_p2: Dict[Tuple[int, int], List[int]] = {}
        p2_on_p1: Dict[Tuple[int, int], List[int]] = {}
        for op1_i, M1 in enumerate(pd1.mats):
            for oi in pd1.cch[op1_i]:
                SM = base.mat_mul(O3Z[oi], M1)
                p1_on_p2[(op1_i, oi)] = [
                    pd2.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd2.p)]  # type: ignore[index]
                    for st in pd2.states
                ]
        for op2_i, M2 in enumerate(pd2.mats):
            for oi in pd2.cch[op2_i]:
                SM = base.mat_mul(O3Z[oi], M2)
                p2_on_p1[(op2_i, oi)] = [
                    pd1.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd1.p)]  # type: ignore[index]
                    for st in pd1.states
                ]
        p3_on_p1: Dict[Tuple[int, int], List[int]] = {}
        p3_on_p2: Dict[Tuple[int, int], List[int]] = {}
        for op3_i, M3 in enumerate(pd3.mats):
            for oi in pd3.cch[op3_i]:
                SM = base.mat_mul(O3Z[oi], M3)
                p3_on_p1[(op3_i, oi)] = [
                    pd1.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd1.p)]  # type: ignore[index]
                    for st in pd1.states
                ]
                p3_on_p2[(op3_i, oi)] = [
                    pd2.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), pd2.p)]  # type: ignore[index]
                    for st in pd2.states
                ]
        # Cache bad_pair check for A1, A2, R3
        def a1_ok(oi: int, op1_i: int, s1i: int, s2i: int) -> bool:
            n2_img = p1_on_p2[(op1_i, oi)][s2i]
            oact = pd1.o_act[oi]
            return all((oact[t1], n2_img) in w_star for t1 in pd1.tlines[(op1_i, s1i)])

        def a2_ok(oi: int, op2_i: int, s1i: int, s2i: int) -> bool:
            n1_img = p2_on_p1[(op2_i, oi)][s1i]
            oact = pd2.o_act[oi]
            return all((n1_img, oact[t2]) in w_star for t2 in pd2.tlines[(op2_i, s2i)])

        def r3_ok(oi: int, op3_i: int, s1i: int, s2i: int) -> bool:
            return (p3_on_p1[(op3_i, oi)][s1i], p3_on_p2[(op3_i, oi)][s2i]) in w_star

        for s1i, s2i, ski in rem:
            opC1, opC2 = pk.states[ski]["ops"]
            C1, C2 = pk.mats[opC1], pk.mats[opC2]
            badC1 = [o for o in pk.cch[opC1] if not ck_ok(o, opC1, s1i, s2i)]
            badC2 = [o for o in pk.cch[opC2] if not ck_ok(o, opC2, s1i, s2i)]
            bad_c_pairs = []
            for o1 in badC1:
                w1 = base.sm_walls(O3Z[o1], C1)
                for o2 in badC2:
                    w12 = w1 + base.sm_walls(O3Z[o2], C2)
                    if base.find_farkas_cert(w12) is None:
                        bad_c_pairs.append((o1, o2, w12))
            if not bad_c_pairs:
                f2_cnt += 1
                continue
            closed3 = False
            for tag, pdata, op_list, fn in (
                ("A1", pd1, pd1.states[s1i]["ops"], a1_ok),
                ("A2", pd2, pd2.states[s2i]["ops"], a2_ok),
            ):
                for opX in op_list:
                    Xmat = pdata.mats[opX]
                    badX = [o for o in pdata.cch[opX] if not fn(o, opX, s1i, s2i)]
                    ok_x = True
                    for _, _, w12 in bad_c_pairs:
                        for ox in badX:
                            if base.find_farkas_cert(w12 + base.sm_walls(O3Z[ox], Xmat)) is None:
                                ok_x = False
                                break
                        if not ok_x:
                            break
                    if ok_x:
                        closed3 = True
                        break
                if closed3:
                    break
            if closed3:
                f3_cnt += 1
                continue
            ok_r3 = True
            for s3i in range(len(pd3.states)):
                opR1, opR2 = pd3.states[s3i]["ops"]
                R1, R2 = pd3.mats[opR1], pd3.mats[opR2]
                badR1 = [o for o in pd3.cch[opR1] if not r3_ok(o, opR1, s1i, s2i)]
                badR2 = [o for o in pd3.cch[opR2] if not r3_ok(o, opR2, s1i, s2i)]
                done = False
                for Rmat, badR in ((R1, badR1), (R2, badR2)):
                    ok_s = True
                    for _, _, w12 in bad_c_pairs:
                        for orx in badR:
                            if base.find_farkas_cert(w12 + base.sm_walls(O3Z[orx], Rmat)) is None:
                                ok_s = False
                                break
                        if not ok_s:
                            break
                    if ok_s:
                        done = True
                        break
                if not done:
                    ok_j = True
                    for _, _, w12 in bad_c_pairs:
                        for or1 in badR1:
                            w123 = w12 + base.sm_walls(O3Z[or1], R1)
                            for or2 in badR2:
                                if base.find_farkas_cert(w123 + base.sm_walls(O3Z[or2], R2)) is None:
                                    ok_j = False
                                    break
                            if not ok_j:
                                break
                        if not ok_j:
                            break
                    if ok_j:
                        done = True
                if not done:
                    ok_r3 = False
                    break
            if ok_r3:
                fr3_cnt += 1
            else:
                surv.append((s1i, s2i, ski))
    elif rem:
        farkas_skipped = True
        surv = list(rem)

    # Fixed-point closure on surviving triples via decoupled C/pk -> W_3prime
    iter1_cnt = 0
    if surv and len(surv) <= 50:
        surv_set = set(surv)
        for _ in range(10):
            added = []
            for s1i, s2i, ski in sorted(surv_set):
                found = False
                for opk_i in pk.states[ski]["ops"]:
                    ok_f = True
                    for oi in pk.cch[opk_i]:
                        n1 = pk_on_p1[(opk_i, oi)][s1i]
                        n2 = pk_on_p2[(opk_i, oi)][s2i]
                        if (n1, n2) not in w_star:
                            oact = pk.o_act[oi]
                            for tk in pk.tlines[(opk_i, ski)]:
                                if (n1, n2, oact[tk]) in surv_set:
                                    ok_f = False
                                    break
                            if not ok_f:
                                break
                    if ok_f:
                        found = True
                        break
                if found:
                    added.append((s1i, s2i, ski))
            if not added:
                break
            iter1_cnt += len(added)
            surv_set.difference_update(added)
        surv = sorted(surv_set)

    total = len(bad_pairs) * len(pk.states)
    return {
        "killer_p": pk.p,
        "bad_pairs": len(bad_pairs),
        "total_triples": total,
        "decoupled": dec_cnt,
        "farkas_2mat": f2_cnt,
        "farkas_3mat": f3_cnt,
        "farkas_r3": fr3_cnt,
        "farkas_skipped": farkas_skipped,
        "iter1_fixed_pt": iter1_cnt,
        "surviving": len(surv),
        "closed_100pct": len(surv) == 0,
    }


def bench_pair_full(
    name: str,
    pd1: PrimeData,
    pd2: PrimeData,
    pd3: PrimeData,
    eng: Mod36Engine,
    split_name: str,
    killer_pds: List[PrimeData],
    time_budget_s: float = 120.0,
) -> Dict:
    t0 = time.perf_counter()
    tris = SPLITS[split_name]
    n1, n2 = len(pd1.states), len(pd2.states)
    total_pairs = n1 * n2
    w_set: Set[Tuple[int, int]] = set()
    tot_m12 = 0
    tot_r3 = 0
    zero_r3_slots = 0
    tot_slots = 0
    timed_out = False
    processed = 0

    for s1i in range(n1):
        for s2i in range(n2):
            if time.perf_counter() - t0 > time_budget_s:
                timed_out = True
                break
            coupled = build_coupled_pair(pd1, s1i, pd2, s2i)
            ok_all = True
            slot_m12 = 0
            slot_r3 = 0
            slot_zr3 = 0
            for tri in tris:
                ok, nm, nr, _ = eng.solve_slot(coupled, tri, do_r3_lift=True)
                if not ok:
                    ok_all = False
                    break
                slot_m12 += nm
                slot_r3 += nr
                if nr == 0:
                    slot_zr3 += 1
            processed += 1
            if ok_all:
                w_set.add((s1i, s2i))
                tot_m12 += slot_m12
                tot_r3 += slot_r3
                zero_r3_slots += slot_zr3
                tot_slots += len(tris)
        if timed_out:
            break

    elapsed_w = time.perf_counter() - t0
    if timed_out:
        rate = len(w_set) / max(1, processed)
        return {
            "name": name,
            "pair": [pd1.p, pd2.p],
            "split": split_name,
            "total_pairs": total_pairs,
            "processed": processed,
            "timed_out": True,
            "elapsed_s": round(elapsed_w, 2),
            "sample_w_count": len(w_set),
            "sample_w_pct": round(rate * 100.0, 2),
            "projected_slots": int(round(rate * total_pairs * len(tris))),
            "projected_m12_mats": int(round(tot_m12 / max(1, len(w_set)) * rate * total_pairs)),
            "projected_r3_mats": int(round(tot_r3 / max(1, len(w_set)) * rate * total_pairs)),
        }

    w_star, hops = run_avalanche(pd1, pd2, pd3, w_set)
    bad = [(i, j) for i in range(n1) for j in range(n2) if (i, j) not in w_star]
    killers = [test_killer_escape(pd1, pd2, pd3, pk, w_star, bad) for pk in killer_pds]

    # Projection from Phase 8 SplitWalkW4 calibration:
    # 1,564 slots (4 shards, 391 pairs x 4) compiled in ~30-60s (~400 slots/shard, ~1,500 slots/shard feasible)
    proj_shards = max(1, math.ceil(tot_slots / 1500)) if tot_slots else 0
    # Conservative estimate: ~0.045s per slot total Lean build + check, parallel ~2-3 shards
    proj_ci_min = round((tot_slots * 0.055) / 60.0 + (len(hops) * 0.08) + 0.5, 2)

    return {
        "name": name,
        "pair": [pd1.p, pd2.p],
        "split": split_name,
        "total_pairs": total_pairs,
        "timed_out": False,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "elapsed_w_s": round(elapsed_w, 2),
        "w_init": len(w_set),
        "w_init_pct": round(len(w_set) / total_pairs * 100.0, 2),
        "w_slots": tot_slots,
        "zero_r3_slots": zero_r3_slots,
        "zero_r3_pct": round(zero_r3_slots / max(1, tot_slots) * 100.0, 2),
        "tot_m12_mats": tot_m12,
        "tot_r3_mats": tot_r3,
        "avg_m12_per_slot": round(tot_m12 / max(1, tot_slots), 2),
        "avg_r3_per_slot": round(tot_r3 / max(1, tot_slots), 2),
        "avalanche_final": len(w_star),
        "avalanche_pct": round(len(w_star) / total_pairs * 100.0, 2),
        "avalanche_hops": len(hops),
        "avalanche_trace": hops,
        "stubborn_pairs": len(bad),
        "killers": killers,
        "projected_shards_1500slots": proj_shards,
        "projected_ci_min": proj_ci_min,
    }


def bench_pair_strided(
    name: str,
    pd1: PrimeData,
    pd2: PrimeData,
    eng: Mod36Engine,
    split_name: str,
    sample_size: int = 500,
) -> Dict:
    t0 = time.perf_counter()
    tris = SPLITS[split_name]
    n1, n2 = len(pd1.states), len(pd2.states)
    total_pairs = n1 * n2
    stride = max(1, total_pairs // sample_size)
    indices = [idx for idx in range(0, total_pairs, stride)][:sample_size]
    w_ok = 0
    tot_m12 = 0
    tot_r3 = 0
    zero_r3 = 0
    tot_slots = 0
    for flat in indices:
        s1i, s2i = divmod(flat, n2)
        coupled = build_coupled_pair(pd1, s1i, pd2, s2i)
        ok_all = True
        sm = sr = sz = 0
        for tri in tris:
            ok, nm, nr, _ = eng.solve_slot(coupled, tri, do_r3_lift=True)
            if not ok:
                ok_all = False
                break
            sm += nm
            sr += nr
            if nr == 0:
                sz += 1
        if ok_all:
            w_ok += 1
            tot_m12 += sm
            tot_r3 += sr
            zero_r3 += sz
            tot_slots += len(tris)
    dt = time.perf_counter() - t0
    rate = w_ok / len(indices)
    proj_slots = int(round(rate * total_pairs * len(tris)))
    proj_shards = max(1, math.ceil(proj_slots / 1500))
    proj_ci_min = round((proj_slots * 0.055) / 60.0 + 1.0, 2)
    return {
        "name": name,
        "pair": [pd1.p, pd2.p],
        "split": split_name,
        "mode": "strided_sample",
        "sample_size": len(indices),
        "total_pairs": total_pairs,
        "elapsed_s": round(dt, 2),
        "sample_w_ok": w_ok,
        "sample_w_pct": round(rate * 100.0, 2),
        "zero_r3_pct": round(zero_r3 / max(1, tot_slots) * 100.0, 2),
        "avg_m12_per_slot": round(tot_m12 / max(1, tot_slots), 2),
        "avg_r3_per_slot": round(tot_r3 / max(1, tot_slots), 2),
        "projected_w_pairs": int(round(rate * total_pairs)),
        "projected_slots": proj_slots,
        "projected_m12_mats": int(round(tot_m12 / max(1, w_ok) * rate * total_pairs)),
        "projected_r3_mats": int(round(tot_r3 / max(1, w_ok) * rate * total_pairs)),
        "projected_shards_1500slots": proj_shards,
        "projected_ci_min": proj_ci_min,
        "projected_full_py_s": round(dt * (total_pairs / len(indices)), 1),
    }


def empirical_prime_check(
    name: str,
    qual_pred,
    pds: Dict[int, PrimeData],
    pd3: PrimeData,
    p1: int,
    p2: int,
    limit: int = 10_000,
) -> Dict:
    t0 = time.perf_counter()
    pd1, pd2 = pds[p1], pds[p2]
    checked = 0
    fails = 0
    n = 1
    while checked < limit:
        M = 6 * n + 1
        if qual_pred(M) and base.is_prime(M):
            seed = base.find_one_sphere_seed(2 * M)
            assert seed is not None, (name, n, M)
            a1 = pd1.sig_idx[base.canon_proj(seed, p1)]  # type: ignore[index]
            a2 = pd2.sig_idx[base.canon_proj(seed, p2)]  # type: ignore[index]
            ok = False
            for Mat, d in build_coupled_pair(pd1, a1, pd2, a2):
                w = base.mat_vec(Mat, seed)
                w = (w[0] // d, w[1] // d, w[2] // d)
                if base.check_point_c1(w, n):
                    ok = True
                    break
                a3 = pd3.sig_idx[base.canon_proj(w, 3)]  # type: ignore[index]
                for ri in pd3.states[a3]["ops"]:
                    wr = base.mat_vec(pd3.mats[ri], w)
                    if base.check_point_c1((wr[0] // 3, wr[1] // 3, wr[2] // 3), n):
                        ok = True
                        break
                if ok:
                    break
            if not ok:
                # One step via any extra prime in pds not in {p1, p2}
                for px, pdx in pds.items():
                    if px in (3, p1, p2):
                        continue
                    if base.legendre(-2 * M, px) != 1:
                        continue
                    ax = pdx.sig_idx[base.canon_proj(seed, px)]  # type: ignore[index]
                    for ri in pdx.states[ax]["ops"]:
                        wx = base.mat_vec(pdx.mats[ri], seed)
                        wx = (wx[0] // px, wx[1] // px, wx[2] // px)
                        if base.check_point_c1(wx, n):
                            ok = True
                            break
                        a3 = pd3.sig_idx[base.canon_proj(wx, 3)]  # type: ignore[index]
                        for r3i in pd3.states[a3]["ops"]:
                            wr = base.mat_vec(pd3.mats[r3i], wx)
                            if base.check_point_c1((wr[0] // 3, wr[1] // 3, wr[2] // 3), n):
                                ok = True
                                break
                        if ok:
                            break
                    if ok:
                        break
            if not ok:
                fails += 1
            checked += 1
        n += 1
    return {
        "name": name,
        "primes_checked": checked,
        "max_M_checked": 6 * (n - 1) + 1,
        "failures": fails,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> None:
    t_all = time.perf_counter()
    print("[8A.1] Verifying cone partitions (0split, 2split, 4tri)...")
    verify_cone_partitions()

    print("[8A.1] Building prime split operators & verifying exact p(p+1)/2 states...")
    pds = {p: PrimeData(p) for p in (3, 5, 7, 11, 13, 17)}
    state_counts = {
        str(p): {
            "ops": len(pds[p].ops),
            "states": len(pds[p].states),
            "expected_p_p1_div2": p * (p + 1) // 2,
            "verified": len(pds[p].states) == p * (p + 1) // 2,
        }
        for p in (3, 5, 7, 11, 13, 17)
    }
    print("  Verified:", {k: v["states"] for k, v in state_counts.items()})

    print("[8A.1] Computing exact rational densities...")
    densities = compute_exact_densities()

    eng = Mod36Engine(pds[3])

    print("[8A.1] Benchmarking Route A1 base {5, 13} (1,365 states) across 4tri, 2split, 0split...")
    a1_results = []
    for sp in ("4tri", "2split", "0split"):
        r = bench_pair_full(
            f"A1_{sp}", pds[5], pds[13], pds[3], eng, sp,
            killer_pds=[pds[7], pds[11], pds[17]],
            time_budget_s=120.0 if sp == "4tri" else 40.0,
        )
        a1_results.append(r)
        print(f"  A1 {sp}: W={r.get('w_init', r.get('sample_w_count'))}/{r['total_pairs']} (to={r['timed_out']}) -> av={r.get('avalanche_final')} (stubborn={r.get('stubborn_pairs')}), slots={r.get('w_slots')}, t={r['elapsed_s']}s")
        for k in r.get("killers", []):
            print(f"    killer p={k['killer_p']}: dec={k['decoupled']}, f2={k['farkas_2mat']}, f3={k['farkas_3mat']}, fr3={k['farkas_r3']}, iter1={k['iter1_fixed_pt']}, surv={k['surviving']} ({k['closed_100pct']})")

    print("[8A.1] Benchmarking {5, 11, 13} base {5, 11} (990 states) across 4tri, 2split, 0split...")
    b_results = []
    for sp in ("4tri", "2split", "0split"):
        r = bench_pair_full(
            f"B511_{sp}", pds[5], pds[11], pds[3], eng, sp,
            killer_pds=[pds[13]],
            time_budget_s=120.0 if sp == "4tri" else 40.0,
        )
        b_results.append(r)
        print(f"  {{5,11}} {sp}: W={r.get('w_init', r.get('sample_w_count'))}/{r['total_pairs']} (to={r['timed_out']}) -> av={r.get('avalanche_final')} (stubborn={r.get('stubborn_pairs')}), slots={r.get('w_slots')}, t={r['elapsed_s']}s")
        for k in r.get("killers", []):
            print(f"    killer p={k['killer_p']}: dec={k['decoupled']}, f2={k['farkas_2mat']}, f3={k['farkas_3mat']}, fr3={k['farkas_r3']}, iter1={k['iter1_fixed_pt']}, surv={k['surviving']} ({k['closed_100pct']})")

    print("[8A.1] Benchmarking Route A2 {13, 17} (13,923 states, 500-state strided sample across 0split/2split/4tri)...")
    a2_results = []
    for sp in ("0split", "2split", "4tri"):
        r = bench_pair_strided(f"A2_{sp}", pds[13], pds[17], eng, sp, sample_size=500)
        a2_results.append(r)
        print(f"  A2 {sp} (sample={r['sample_size']}): W={r['sample_w_ok']} ({r['sample_w_pct']}%), proj_slots={r['projected_slots']}, proj_shards={r['projected_shards_1500slots']}, proj_CI={r['projected_ci_min']}m, proj_py={r['projected_full_py_s']}s")

    print("[8A.1] Running 10,000-prime empirical spot-checks for Route A1, {5,11,13}, and Route A2...")
    res = {p: set(split_residues(p)) for p in (5, 7, 11, 13, 17)}
    emp = [
        empirical_prime_check(
            "Route A1: {5,13} n ({7} U {11} U {17})",
            lambda M: (M % 5 in res[5]) and (M % 13 in res[13]) and ((M % 7 in res[7]) or (M % 11 in res[11]) or (M % 17 in res[17])),
            pds, pds[3], 5, 13, 10_000,
        ),
        empirical_prime_check(
            "{5, 11, 13}",
            lambda M: (M % 5 in res[5]) and (M % 11 in res[11]) and (M % 13 in res[13]),
            pds, pds[3], 5, 11, 10_000,
        ),
        empirical_prime_check(
            "Route A2: {13, 17}",
            lambda M: (M % 13 in res[13]) and (M % 17 in res[17]),
            pds, pds[3], 13, 17, 10_000,
        ),
    ]
    for e in emp:
        print(f"  Empirical {e['name']}: {e['primes_checked']} primes, fails={e['failures']}, t={e['elapsed_s']}s")

    out = {
        "phase": "8A.1",
        "description": "Read-only reconnaissance for expanding Conjecture 1 split-prime same-sphere walk (strictly mod 36)",
        "projective_state_counts": state_counts,
        "exact_densities": densities,
        "route_A1_5_13": a1_results,
        "candidate_5_11_13": b_results,
        "route_A2_13_17_sample": a2_results,
        "empirical_10k_primes": emp,
        "total_elapsed_s": round(time.perf_counter() - t_all, 2),
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"[8A.1] Saved certificate ({OUT_PATH.stat().st_size:,} bytes) in {out['total_elapsed_s']}s.")


if __name__ == "__main__":
    main()
