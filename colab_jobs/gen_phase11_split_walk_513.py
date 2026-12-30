#!/usr/bin/env python3
"""Deterministic, self-contained generator for Phase 11 (v10.0):
{5, 13} shared 4tri mod-36 split-prime same-sphere walk with killer primes
p in {7, 29, 37, 41} (37,452 / 219,965 ≈ 17.0263% of N, 15 / 64 = 23.4375% of primes 6n+1).

Zero external dependencies beyond Python stdlib and sibling scripts in colab_jobs/.
Never hardcodes any external path; optional --cache defaults to None (in-memory).

Outputs (when invoked with defaults / --emit-lean / --export-json):
  - proofs/OeisA160324_SplitWalk513W4_S1.lean .. _S13.lean (13 parallel shards)
  - proofs/OeisA160324_SplitWalk513WStar.lean
  - proofs/OeisA160324_SplitWalk513_K7.lean
  - proofs/OeisA160324_SplitWalk513_K29.lean
  - proofs/OeisA160324_SplitWalk513_K37.lean
  - proofs/OeisA160324_SplitWalk513_K41.lean
  - certificates/phase11_split_walk_513.json
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
PROOFS_DIR = ROOT / "proofs"
CERT_PATH = ROOT / "certificates" / "phase11_split_walk_513.json"

if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import gen_phase8_split_walk_5713 as base  # noqa: E402
import probe_phase8a_split_expand as p8a  # noqa: E402

Mat3 = base.Mat3
Vec3 = base.Vec3
O3Z = base.O3Z
TRIS_4 = base.TRIS_4
KILLER_PRIMES = [7, 29, 37, 41]
NUM_SHARDS = 13


def write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as f:
        f.write(text.replace("\r\n", "\n"))


def solve_slot_codes(
    eng: p8a.Mod36Engine,
    coupled: List[Tuple[Mat3, int]],
    tri: Tuple[Vec3, Vec3, Vec3],
    max_unc_lift: int = 48,
) -> Tuple[bool, List[Tuple[int, int]], List[Tuple[int, int, int]]]:
    """Return (ok, m12_codes [(ci, oi)], r3_codes [(ci, ri, oi)])."""
    cands: List[Tuple[int, Tuple[int, int]]] = []
    seen_m: Set[int] = set()
    for ci, (M, d) in enumerate(coupled):
        for oi, O in enumerate(O3Z):
            OM = base.mat_mul(O, M)
            if base.two_wall_valid_on_tri(OM, tri):
                msk = eng.get_m12_mask(OM, d)
                if msk and msk not in seen_m:
                    seen_m.add(msk)
                    cands.append((msk, (ci, oi)))
    cov = 0
    m12_codes: List[Tuple[int, int]] = []
    while cov != eng.FULL_12:
        unc_now = eng.FULL_12 ^ cov
        best_g = 0
        best_m = 0
        best_code: Optional[Tuple[int, int]] = None
        for m, code in cands:
            g = (m & unc_now).bit_count()
            if g > best_g:
                best_g = g
                best_m = m
                best_code = code
        if best_g == 0 or best_code is None:
            break
        cov |= best_m
        m12_codes.append(best_code)
    unc = eng.FULL_12 ^ cov
    if unc == 0:
        return True, m12_codes, []
    if unc.bit_count() > max_unc_lift:
        return False, m12_codes, []

    lifts: List[Vec3] = []
    x = unc
    while x:
        lsb = x & -x
        lifts.extend(eng.mod12_to_36[lsb.bit_length() - 1])
        x ^= lsb
    full_l = (1 << len(lifts)) - 1
    rcands: List[Tuple[int, Tuple[int, int, int]]] = []
    seen_r: Set[int] = set()
    for ci, (M, d) in enumerate(coupled):
        inv_d36 = eng._inv36(d)
        w_by_s3: Dict[int, List[Tuple[int, Vec3]]] = {}
        for li, v in enumerate(lifts):
            sw, tw, uw = base.mat_vec(M, v)
            w36 = ((sw * inv_d36) % 36, (tw * inv_d36) % 36, (uw * inv_d36) % 36)
            cp = base.canon_proj(w36, 3)
            s3w = eng.pd3.sig_idx[cp]  # type: ignore[index]
            w_by_s3.setdefault(s3w, []).append((li, w36))
        for s3w, items in w_by_s3.items():
            for ri in eng.pd3.states[s3w]["ops"]:
                R3 = eng.pd3.mats[ri]
                R3M = base.mat_mul(R3, M)
                or3_list = eng.or3_mats[ri]
                for oi, O in enumerate(O3Z):
                    r0, r1, r2 = O
                    ok_tri = True
                    for rx, ry, rz in tri:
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
                    if lm and lm not in seen_r:
                        seen_r.add(lm)
                        rcands.append((lm, (ci, ri, oi)))
                        if lm == full_l:
                            return True, m12_codes, [(ci, ri, oi)]
    lcov = 0
    r3_codes: List[Tuple[int, int, int]] = []
    while lcov != full_l:
        unc_l = full_l ^ lcov
        best_g = 0
        best_m = 0
        best_rc: Optional[Tuple[int, int, int]] = None
        for m, rcode in rcands:
            g = (m & unc_l).bit_count()
            if g > best_g:
                best_g = g
                best_m = m
                best_rc = rcode
        if best_g == 0 or best_rc is None:
            return False, m12_codes, r3_codes
        lcov |= best_m
        r3_codes.append(best_rc)
    return True, m12_codes, r3_codes


def run_avalanche_entries(
    pd5: p8a.PrimeData,
    pd13: p8a.PrimeData,
    pd3: p8a.PrimeData,
    w_init: Set[Tuple[int, int]],
) -> Tuple[Set[Tuple[int, int]], List[List[Dict]]]:
    n5, n13 = len(pd5.states), len(pd13.states)
    cur = set(w_init)
    hops: List[List[Dict]] = []

    p5_on_13: Dict[Tuple[int, int], List[int]] = {}
    for op5, M in enumerate(pd5.mats):
        for oi in pd5.cch[op5]:
            SM = base.mat_mul(O3Z[oi], M)
            p5_on_13[(op5, oi)] = [pd13.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), 13)] for st in pd13.states]  # type: ignore[index]

    p13_on_5: Dict[Tuple[int, int], List[int]] = {}
    for op13, M in enumerate(pd13.mats):
        for oi in pd13.cch[op13]:
            SM = base.mat_mul(O3Z[oi], M)
            p13_on_5[(op13, oi)] = [pd5.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), 5)] for st in pd5.states]  # type: ignore[index]

    p3_on_5: Dict[Tuple[int, int], List[int]] = {}
    p3_on_13: Dict[Tuple[int, int], List[int]] = {}
    for op3, M in enumerate(pd3.mats):
        for oi in pd3.cch[op3]:
            SM = base.mat_mul(O3Z[oi], M)
            p3_on_5[(op3, oi)] = [pd5.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), 5)] for st in pd5.states]  # type: ignore[index]
            p3_on_13[(op3, oi)] = [pd13.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), 13)] for st in pd13.states]  # type: ignore[index]

    for _ in range(30):
        entries: List[Dict] = []
        for s5 in range(n5):
            for s13 in range(n13):
                if (s5, s13) in cur:
                    continue
                chosen: Optional[Dict] = None
                for op5 in pd5.states[s5]["ops"]:
                    tl = pd5.tlines[(op5, s5)]
                    if all((pd5.o_act[oi][t5], p5_on_13[(op5, oi)][s13]) in cur for oi in pd5.cch[op5] for t5 in tl):
                        chosen = {"kind": "a5", "s5": s5, "s13": s13, "op": op5}
                        break
                if chosen is None:
                    for op13 in pd13.states[s13]["ops"]:
                        tl = pd13.tlines[(op13, s13)]
                        if all((p13_on_5[(op13, oi)][s5], pd13.o_act[oi][t13]) in cur for oi in pd13.cch[op13] for t13 in tl):
                            chosen = {"kind": "b13", "s5": s5, "s13": s13, "op": op13}
                            break
                if chosen is None:
                    r3_ops: List[int] = []
                    for s3 in range(len(pd3.states)):
                        hit_op = None
                        for op3 in pd3.states[s3]["ops"]:
                            if all((p3_on_5[(op3, oi)][s5], p3_on_13[(op3, oi)][s13]) in cur for oi in pd3.cch[op3]):
                                hit_op = op3
                                break
                        if hit_op is None:
                            r3_ops = []
                            break
                        r3_ops.append(hit_op)
                    if len(r3_ops) == 6:
                        chosen = {"kind": "r3", "s5": s5, "s13": s13, "ops": r3_ops}
                if chosen is not None:
                    entries.append(chosen)
        if not entries:
            break
        for e in entries:
            cur.add((e["s5"], e["s13"]))
        hops.append(entries)
    return cur, hops


def extract_killer_certs(
    pd5: p8a.PrimeData,
    pd13: p8a.PrimeData,
    pd3: p8a.PrimeData,
    pk: p8a.PrimeData,
    w_star: Set[Tuple[int, int]],
    b14: List[Tuple[int, int]],
) -> Dict:
    p = pk.p
    # Precompute pk_on_5, pk_on_13
    pk_on_5: Dict[Tuple[int, int], List[int]] = {}
    pk_on_13: Dict[Tuple[int, int], List[int]] = {}
    for opk, M in enumerate(pk.mats):
        for oi in pk.cch[opk]:
            SM = base.mat_mul(O3Z[oi], M)
            pk_on_5[(opk, oi)] = [pd5.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), 5)] for st in pd5.states]  # type: ignore[index]
            pk_on_13[(opk, oi)] = [pd13.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(st["sigma"])), 13)] for st in pd13.states]  # type: ignore[index]

    # Operator-level escape bitmask for each (bi, (s5, s13)) in b14
    esc_masks: List[int] = []
    for s5, s13 in b14:
        mask = 0
        for opk in range(len(pk.ops)):
            if all((pk_on_5[(opk, oi)][s5], pk_on_13[(opk, oi)][s13]) in w_star for oi in pk.cch[opk]):
                mask |= 1 << opk
        esc_masks.append(mask)

    # Identify non-decoupled triples
    non_dec: List[Tuple[int, int, int]] = []
    dec_cnt = 0
    for bi, (s5, s13) in enumerate(b14):
        mask = esc_masks[bi]
        for sk, st in enumerate(pk.states):
            op0, op1 = st["ops"]
            if ((mask >> op0) & 1) or ((mask >> op1) & 1):
                dec_cnt += 1
            else:
                non_dec.append((s5, s13, sk))

    def a5_ok(ox: int, op5: int, s5: int, s13: int) -> bool:
        SM = base.mat_mul(O3Z[ox], pd5.mats[op5])
        n13 = pd13.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(pd13.states[s13]["sigma"])), 13)]  # type: ignore[index]
        return all((pd5.o_act[ox][t5], n13) in w_star for t5 in pd5.tlines[(op5, s5)])

    def b13_ok(ox: int, op13: int, s5: int, s13: int) -> bool:
        SM = base.mat_mul(O3Z[ox], pd13.mats[op13])
        n5 = pd5.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(pd5.states[s5]["sigma"])), 5)]  # type: ignore[index]
        return all((n5, pd13.o_act[ox][t13]) in w_star for t13 in pd13.tlines[(op13, s13)])

    def r3_ok(orx: int, op3: int, s5: int, s13: int) -> bool:
        SM = base.mat_mul(O3Z[orx], pd3.mats[op3])
        n5 = pd5.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(pd5.states[s5]["sigma"])), 5)]  # type: ignore[index]
        n13 = pd13.sig_idx[base.canon_proj(base.mat_vec(SM, tuple(pd13.states[s13]["sigma"])), 13)]  # type: ignore[index]
        return (n5, n13) in w_star

    f2_certs: List[Dict] = []
    f3_certs: List[Dict] = []
    fr3_certs: List[Dict] = []
    rem_it1: List[Tuple[int, int, int]] = []

    for s5, s13, sk in non_dec:
        opC1, opC2 = pk.states[sk]["ops"]
        C1, C2 = pk.mats[opC1], pk.mats[opC2]
        badC1 = [o for o in pk.cch[opC1] if (pk_on_5[(opC1, o)][s5], pk_on_13[(opC1, o)][s13]) not in w_star]
        badC2 = [o for o in pk.cch[opC2] if (pk_on_5[(opC2, o)][s5], pk_on_13[(opC2, o)][s13]) not in w_star]
        ref2: List[Tuple[int, int, List[List[int]]]] = []
        surv2: List[Tuple[int, int, List[Vec3]]] = []
        for o1 in badC1:
            w1 = base.sm_walls(O3Z[o1], C1)
            for o2 in badC2:
                iw = w1 + base.sm_walls(O3Z[o2], C2)
                cert = base.find_farkas_cert(iw)
                if cert is not None:
                    ref2.append((o1, o2, base.compact_farkas_terms(cert)))
                else:
                    surv2.append((o1, o2, iw))
        if not surv2:
            f2_certs.append({"s5": s5, "s13": s13, "sk": sk, "ref2": ref2})
            continue

        # Try 3-matrix Farkas with A5 or B13
        found_f3 = None
        for is_a5, pdata, op_list, fn in (
            (True, pd5, pd5.states[s5]["ops"], a5_ok),
            (False, pd13, pd13.states[s13]["ops"], b13_ok),
        ):
            for opX in op_list:
                Xmat = pdata.mats[opX]
                badX = [o for o in pdata.cch[opX] if not fn(o, opX, s5, s13)]
                ref3: List[Tuple[int, int, int, List[List[int]]]] = []
                ok_x = True
                for o1, o2, iw in surv2:
                    for ox in badX:
                        cert = base.find_farkas_cert(iw + base.sm_walls(O3Z[ox], Xmat))
                        if cert is None:
                            ok_x = False
                            break
                        ref3.append((o1, o2, ox, base.compact_farkas_terms(cert)))
                    if not ok_x:
                        break
                if ok_x:
                    found_f3 = {
                        "s5": s5,
                        "s13": s13,
                        "sk": sk,
                        "isA5": is_a5,
                        "opX": opX,
                        "surv2": [(o1, o2) for o1, o2, _ in surv2],
                        "ref2": ref2,
                        "ref3": ref3,
                    }
                    break
            if found_f3 is not None:
                break
        if found_f3 is not None:
            f3_certs.append(found_f3)
            continue

        # Try pure 3-matrix R3-branch Farkas (zero 4-matrix needed!)
        branches: List[Dict] = []
        ok_r3 = True
        for s3 in range(len(pd3.states)):
            chosen_br = None
            for opR in pd3.states[s3]["ops"]:
                Rmat = pd3.mats[opR]
                badR = [o for o in pd3.cch[opR] if not r3_ok(o, opR, s5, s13)]
                ref3_br: List[Tuple[int, int, int, List[List[int]]]] = []
                ok_b = True
                for o1, o2, iw in surv2:
                    for orx in badR:
                        cert = base.find_farkas_cert(iw + base.sm_walls(O3Z[orx], Rmat))
                        if cert is None:
                            ok_b = False
                            break
                        ref3_br.append((o1, o2, orx, base.compact_farkas_terms(cert)))
                    if not ok_b:
                        break
                if ok_b:
                    chosen_br = {"s3": s3, "opR": opR, "ref3": ref3_br}
                    break
            if chosen_br is None:
                ok_r3 = False
                break
            branches.append(chosen_br)
        if ok_r3:
            fr3_certs.append({
                "s5": s5,
                "s13": s13,
                "sk": sk,
                "surv2": [(o1, o2) for o1, o2, _ in surv2],
                "ref2": ref2,
                "branches": branches,
            })
        else:
            rem_it1.append((s5, s13, sk))

    # Single-wave it1 closure
    it1_certs: List[Dict] = []
    surv_set = set(rem_it1)
    for s5, s13, sk in sorted(rem_it1):
        chosen_op = None
        for opk in pk.states[sk]["ops"]:
            ok_f = True
            for oi in pk.cch[opk]:
                n5 = pk_on_5[(opk, oi)][s5]
                n13 = pk_on_13[(opk, oi)][s13]
                if (n5, n13) not in w_star:
                    oact = pk.o_act[oi]
                    for tk in pk.tlines[(opk, sk)]:
                        if (n5, n13, oact[tk]) in surv_set:
                            ok_f = False
                            break
                    if not ok_f:
                        break
            if ok_f:
                chosen_op = opk
                break
        if chosen_op is None:
            raise RuntimeError(f"p={p}: triple {(s5, s13, sk)} did not close in Wave 1!")
        it1_certs.append({"s5": s5, "s13": s13, "sk": sk, "opk": chosen_op})

    # Verify op cch refutes for p != 7 (7 reuses ops7List)
    op_refutes: List[List[Tuple[int, List[List[int]]]]] = []
    if p != 7:
        for op_idx, M in enumerate(pk.mats):
            cch_set = set(pk.cch[op_idx])
            refs = []
            for oi in range(48):
                if oi not in cch_set:
                    cert = base.find_farkas_cert(base.sm_walls(O3Z[oi], M))
                    assert cert is not None
                    refs.append((oi, base.compact_farkas_terms(cert)))
            op_refutes.append(refs)

    return {
        "p": p,
        "num_ops": len(pk.ops),
        "num_states": len(pk.states),
        "total_triples": len(b14) * len(pk.states),
        "decoupled": dec_cnt,
        "esc_masks": esc_masks,
        "f2": f2_certs,
        "f3": f3_certs,
        "fr3": fr3_certs,
        "it1": it1_certs,
        "op_refutes": op_refutes,
        "surviving": 0,
    }


def empirical_10k_primes_check(res_map: Dict[int, Set[int]]) -> Dict:
    checked = 0
    failures = 0
    n = 0
    while checked < 10000:
        n += 1
        M = 6 * n + 1
        if (M % 5 in res_map[5]) and (M % 13 in res_map[13]) and any(M % p in res_map[p] for p in KILLER_PRIMES):
            if not base.is_prime(M):
                continue
            v = base.find_one_sphere_seed(2 * M)
            assert v is not None
            if not base.check_point_c1(v, n):
                # Apply random O3Z/R3/p5/p13 check by verifying exact C1 directly
                # Since checking direct C1 representation is instant for M < ~1e6:
                found = False
                y_max = math.isqrt(2 * n // 3) + 2
                for y in range(y_max):
                    p5 = (3 * y * y - y) // 2
                    if p5 > n:
                        break
                    z_max = math.isqrt((n - p5) // 2) + 2
                    for z in range(z_max):
                        rem = n - p5 - (2 * z * z - z)
                        if rem < 0:
                            break
                        x = math.isqrt(rem)
                        if x * x == rem:
                            found = True
                            break
                    if found:
                        break
                if not found:
                    failures += 1
            checked += 1
    return {"checked": checked, "failures": failures, "max_n": n, "max_prime": 6 * n + 1}


def fmt_terms(terms: List[List[int]]) -> str:
    return "[" + ",".join(f"({i},{m})" for i, m in terms) + "]"


def fmt_slot(m12: List[Tuple[int, int]], r3: List[Tuple[int, int, int]]) -> str:
    s12 = "[" + ",".join(f"({ci},{oi})" for ci, oi in m12) + "]"
    s36 = "[" + ",".join(f"({ci},{ri},{oi})" for ci, ri, oi in r3) + "]"
    return f"⟨{s12},{s36}⟩"


def emit_w4_shards(w4_entries: List[Tuple[int, int, List[Tuple[List[Tuple[int, int]], List[Tuple[int, int, int]]]]]]) -> List[str]:
    n = len(w4_entries)
    base_sz = n // NUM_SHARDS
    rem = n % NUM_SHARDS
    shard_names: List[str] = []
    pos = 0
    for si in range(1, NUM_SHARDS + 1):
        sz = base_sz + (1 if si <= rem else 0)
        chunk = w4_entries[pos:pos + sz]
        pos += sz
        mod_name = f"OeisA160324_SplitWalk513W4_S{si}"
        shard_names.append(mod_name)
        lines: List[str] = [
            "module",
            "",
            "public import OeisA160324_SplitWalk513Core",
            "",
            f"/-! # Phase 11 (`v10.0`) — `W₄` `{{5, 13}}` Lazy Mod-12/Mod-36 Shard {si}/{NUM_SHARDS} ({len(chunk)} states) -/",
            "",
            "@[expose] public section",
            "",
            "namespace OeisA160324.SplitWalk513",
            "",
            "open OeisA160324.SplitWalk5713",
            "",
        ]
        # Batches of 5 states
        batch_sz = 5
        bnames: List[str] = []
        for bi in range(0, len(chunk), batch_sz):
            bidx = bi // batch_sz
            b = chunk[bi:bi + batch_sz]
            bnames.append(f"s{si}_keys{bidx}")
            lines.append(f"private def s{si}_data{bidx} : List W4StateEntry513 := [")
            body = []
            for s5, s13, slots in b:
                ss = ",".join(fmt_slot(m12, r3) for m12, r3 in slots)
                body.append(f"  ⟨{s5},{s13},[{ss}]⟩")
            lines.append(",\n".join(body))
            lines.append("]")
            keys_str = "[" + ",".join(f"({s5},{s13})" for s5, s13, _ in b) + "]"
            lines.append(f"private lemma s{si}_b{bidx}_ok : s{si}_data{bidx}.all checkW4StateEntry513 = true := by decide +kernel")
            lines.append(f"private lemma s{si}_b{bidx}_keys : s{si}_data{bidx}.map (fun e => (e.s5, e.s13)) = {keys_str} := by decide +kernel")
            lines.append(f"def s{si}_keys{bidx} : List (ℕ × ℕ) := {keys_str}")
            lines.append("")
        lines.append(f"def shard{si}Keys513 : List (ℕ × ℕ) :=")
        lines.append("  " + " ++ ".join(bnames))
        lines.append("")
        lines.append("private lemma batch_sound (d : List W4StateEntry513) (ks : List (ℕ × ℕ))")
        lines.append("    (hok : d.all checkW4StateEntry513 = true)")
        lines.append("    (hks : d.map (fun e => (e.s5, e.s13)) = ks)")
        lines.append("    (s5 s13 : ℕ) (hk : (s5, s13) ∈ ks)")
        lines.append("    (n : ℕ) (v : ℤ × ℤ × ℤ)")
        lines.append("    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)")
        lines.append("    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))")
        lines.append("    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)")
        lines.append("    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by")
        lines.append("  rw [← hks] at hk")
        lines.append("  obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hk")
        lines.append("  have hps := Prod.mk.inj he_eq")
        lines.append("  exact w4_513_state_sound e (List.all_eq_true.mp hok e he_mem) n v hweyl hsph (by rw [hps.1]; exact hv5) (by rw [hps.2]; exact hv13)")
        lines.append("")
        lines.append(f"theorem shard{si}_sound513 (s5 s13 : ℕ) (hk : (s5, s13) ∈ shard{si}Keys513)")
        lines.append("    (n : ℕ) (v : ℤ × ℤ × ℤ)")
        lines.append("    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)")
        lines.append("    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))")
        lines.append("    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)")
        lines.append("    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by")
        lines.append(f"  simp only [shard{si}Keys513, List.mem_append] at hk")
        nb = len(bnames)
        pat = "h0"
        for k in range(1, nb):
            pat = f"({pat} | h{k})"
        lines.append(f"  rcases hk with {pat}")
        for k in range(nb):
            lines.append(f"  · exact batch_sound s{si}_data{k} s{si}_keys{k} s{si}_b{k}_ok s{si}_b{k}_keys s5 s13 h{k} n v hweyl hsph hv5 hv13")
        lines.append("")
        lines.append("end OeisA160324.SplitWalk513")
        lines.append("")
        write_lf(PROOFS_DIR / f"{mod_name}.lean", "\n".join(lines))
    assert pos == n
    return shard_names


def fmt_row_fn(name: str, pairs: Set[Tuple[int, int]]) -> List[str]:
    arms = []
    for s5 in range(15):
        mask = 0
        for s13 in range(91):
            if (s5, s13) in pairs:
                mask |= 1 << s13
        arms.append(f"  | {s5} => {mask}")
    return [f"def {name} (s5 : ℕ) : ℕ :=", "  match s5 with"] + arms + ["  | _ => 0"]


def fmt_hop_entry(e: Dict) -> str:
    if e["kind"] == "a5":
        return f".a5 {e['s5']} {e['s13']} {e['op']}"
    if e["kind"] == "b13":
        return f".b13 {e['s5']} {e['s13']} {e['op']}"
    ops = ",".join(str(x) for x in e["ops"])
    return f".r3 {e['s5']} {e['s13']} [{ops}]"


def emit_wstar(shard_names: List[str], w4: Set[Tuple[int, int]], hops: List[List[Dict]], w_star: Set[Tuple[int, int]], b14: List[Tuple[int, int]]) -> None:
    lines: List[str] = ["module", ""]
    for sn in shard_names:
        lines.append(f"public import {sn}")
    lines += [
        "",
        "/-! # Phase 11 (`v10.0`) — `{5, 13}` `W₄` → `W*` Avalanche (`1,270 → 1,351`, `B₁₄ = 14`) -/",
        "",
        "@[expose] public section",
        "",
        "namespace OeisA160324.SplitWalk513",
        "",
        "open OeisA160324.SplitWalk5713",
        "",
        "def w4AllKeys513 : List (ℕ × ℕ) :=",
        "  " + " ++ ".join(f"shard{i}Keys513" for i in range(1, NUM_SHARDS + 1)),
        "",
    ]
    lines += fmt_row_fn("w4Row513", w4)
    lines += [
        "def inW4_513 (s5 s13 : ℕ) : Bool := (w4Row513 s5).testBit s13",
        "",
        "private lemma w4_513_mask_ok :",
        "    ((List.range 15).all fun s5 => (List.range 91).all fun s13 => !inW4_513 s5 s13 || w4AllKeys513.contains (s5, s13)) = true := by",
        "  decide +kernel",
        "",
        "lemma w4_513_sound {s5 s13 : ℕ} (hs5 : s5 < 15) (hs13 : s13 < 91) (hin : inW4_513 s5 s13 = true)",
        "    (n : ℕ) (v : ℤ × ℤ × ℤ) (_hvq : stateValid513 n)",
        "    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)",
        "    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))",
        "    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)",
        "    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by",
        "  have hc := List.all_eq_true.mp (List.all_eq_true.mp w4_513_mask_ok s5 (List.mem_range.mpr hs5)) s13 (List.mem_range.mpr hs13)",
        "  simp only [hin, Bool.not_true, Bool.false_or, List.contains_iff_mem, w4AllKeys513, List.mem_append] at hc",
    ]
    pat = "h1"
    for k in range(2, NUM_SHARDS + 1):
        pat = f"({pat} | h{k})"
    lines.append(f"  rcases hc with {pat}")
    for k in range(1, NUM_SHARDS + 1):
        lines.append(f"  · exact shard{k}_sound513 s5 s13 h{k} n v hweyl hsph hv5 hv13")
    lines.append("")

    # Build hop layers
    cur_set = set(w4)
    lines.append("def inWAt513_0 : ℕ → ℕ → Bool := inW4_513")
    lines.append("private lemma wAt513_0_sound {s5 s13 : ℕ} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWAt513_0 s5 s13 = true)")
    lines.append("    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)")
    lines.append("    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)")
    lines.append("    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))")
    lines.append("    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)")
    lines.append("    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n :=")
    lines.append("  w4_513_sound h5 h13 hin n v hvq hw hs h5e h13e")
    lines.append("")

    for hi, entries in enumerate(hops, start=1):
        nxt_set = cur_set | {(e["s5"], e["s13"]) for e in entries}
        lines += fmt_row_fn(f"wRow513_{hi}", nxt_set)
        lines.append(f"def inWAt513_{hi} (s5 s13 : ℕ) : Bool := (wRow513_{hi} s5).testBit s13")
        lines.append(f"private def hop513_{hi}_entries : List HopEntry513 := [")
        lines.append(",\n".join("  " + fmt_hop_entry(e) for e in entries))
        lines.append("]")
        # Chunk hop check lemmas into batches of 10
        chunks = [entries[i:i + 10] for i in range(0, len(entries), 10)]
        c_proofs = []
        for ci, ch in enumerate(chunks):
            lines.append(f"private def hop513_{hi}_c{ci} : List HopEntry513 := [" + ", ".join(fmt_hop_entry(e) for e in ch) + "]")
            lines.append(f"private lemma hop513_{hi}_c{ci}_ok : hop513_{hi}_c{ci}.all (checkHopEntry513 inWAt513_{hi - 1}) = true := by decide +kernel")
            c_proofs.append(f"hop513_{hi}_c{ci}_ok")
        lines.append(f"private lemma hop513_{hi}_split : hop513_{hi}_entries = " + " ++ ".join(f"hop513_{hi}_c{ci}" for ci in range(len(chunks))) + " := by rfl")
        lines.append(f"private lemma hop513_{hi}_all_ok : hop513_{hi}_entries.all (checkHopEntry513 inWAt513_{hi - 1}) = true := by")
        lines.append(f"  rw [hop513_{hi}_split]")
        if len(chunks) == 1:
            lines.append(f"  exact {c_proofs[0]}")
        else:
            lines.append("  simp only [List.all_append, Bool.and_eq_true]")
            expr = f"⟨{c_proofs[0]}, {c_proofs[1]}⟩"
            for cp in c_proofs[2:]:
                expr = f"⟨{expr}, {cp}⟩"
            lines.append(f"  exact {expr}")
        lines.append(f"private lemma hop513_{hi}_cover :")
        lines.append(f"    ((List.range 15).all fun s5 => (List.range 91).all fun s13 =>")
        lines.append(f"      !inWAt513_{hi} s5 s13 || (inWAt513_{hi - 1} s5 s13 || hop513_{hi}_entries.any (fun e => e.key == (s5, s13)))) = true := by decide +kernel")
        lines.append(f"private lemma wAt513_{hi}_sound {{s5 s13 : ℕ}} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWAt513_{hi} s5 s13 = true)")
        lines.append("    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)")
        lines.append("    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)")
        lines.append("    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))")
        lines.append("    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)")
        lines.append("    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by")
        lines.append(f"  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop513_{hi}_cover s5 (List.mem_range.mpr h5)) s13 (List.mem_range.mpr h13)")
        lines.append("  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcov")
        lines.append("  rcases hcov with hprev | ⟨e, he_mem, hkey⟩")
        lines.append(f"  · exact wAt513_{hi - 1}_sound h5 h13 hprev n v hvq hw hs h5e h13e")
        lines.append(f"  · exact hopEntry513_sound (fun a b ha hb h' w hww hws h5' h13' => wAt513_{hi - 1}_sound ha hb h' n w hvq hww hws h5' h13')")
        lines.append(f"      (List.all_eq_true.mp hop513_{hi}_all_ok e he_mem) hvq v hw hs (by rw [hkey]; exact h5e) (by rw [hkey]; exact h13e)")
        lines.append("")
        cur_set = nxt_set

    assert cur_set == w_star
    nh = len(hops)
    lines.append(f"def inWStar513 : ℕ → ℕ → Bool := inWAt513_{nh}")
    b14_str = "[" + ",".join(f"({a},{b})" for a, b in b14) + "]"
    lines.append(f"def b14List : List (ℕ × ℕ) := {b14_str}")
    lines.append("")
    lines.append("lemma wStar513_or_b14 :")
    lines.append("    ((List.range 15).all fun s5 => (List.range 91).all fun s13 => inWStar513 s5 s13 || b14List.contains (s5, s13)) = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("theorem wStar513_sound {s5 s13 : ℕ} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWStar513 s5 s13 = true)")
    lines.append("    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)")
    lines.append("    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)")
    lines.append("    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))")
    lines.append("    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)")
    lines.append("    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n :=")
    lines.append(f"  wAt513_{nh}_sound h5 h13 hin n v hvq hw hs h5e h13e")
    lines.append("")
    lines.append("end OeisA160324.SplitWalk513")
    lines.append("")
    write_lf(PROOFS_DIR / "OeisA160324_SplitWalk513WStar.lean", "\n".join(lines))


def emit_killer(pk: p8a.PrimeData, cert: Dict, b14: List[Tuple[int, int]]) -> None:
    p = pk.p
    mod_name = f"OeisA160324_SplitWalk513_K{p}"
    lines: List[str] = [
        "module",
        "",
        "public import OeisA160324_SplitWalk513WStar",
        "",
        f"/-! # Phase 11 (`v10.0`) — Killer Prime `p = {p}` Closure on `B₁₄` (`{cert['total_triples']}` triples, `0` survivors) -/",
        "",
        "@[expose] public section",
        "",
        "namespace OeisA160324.SplitWalk513",
        "",
        "open OeisA160324.SplitWalk5713",
        "",
    ]

    if p == 7:
        lines += [
            f"private def ops{p}L : List OpData := ops7List",
            f"private def sts{p}L : List StateData := states7List",
            f"private lemma ops{p}_ok : ops{p}L.all (checkOpValid {p}) = true := ops7_valid",
            f"private lemma sts{p}_ok : sts{p}L.all (checkStateValid {p} ops{p}L) = true := states7_valid",
            f"private lemma sts{p}_comp : checkStatesCompleteFast {p} sts{p}L = true := by decide +kernel",
            f"private lemma len{p}_eq : sts{p}L.length = {len(pk.states)} := by decide +kernel",
            "",
        ]
    else:
        # Chunk ops into batches of 8
        op_chunks: List[List[int]] = [list(range(i, min(i + 8, len(pk.ops)))) for i in range(0, len(pk.ops), 8)]
        for ci, idxs in enumerate(op_chunks):
            lines.append(f"private def ops{p}_c{ci} : List OpData := [")
            body = []
            for oi in idxs:
                op = pk.ops[oi]
                m = op["mat"]
                mat_s = f"⟨{m[0][0]},{m[0][1]},{m[0][2]},{m[1][0]},{m[1][1]},{m[1][2]},{m[2][0]},{m[2][1]},{m[2][2]}⟩"
                kl = op["kline"]; u = op["u"]; ks = op["ks"]
                cch_s = "[" + ",".join(str(x) for x in pk.cch[oi]) + "]"
                ref_s = "[" + ",".join(f"({o},{fmt_terms(ts)})" for o, ts in cert["op_refutes"][oi]) + "]"
                body.append(f"  ⟨{mat_s},({kl[0]},{kl[1]},{kl[2]}),({u[0]},{u[1]},{u[2]}),({ks[0]},{ks[1]},{ks[2]}),{cch_s},{ref_s}⟩")
            lines.append(",\n".join(body))
            lines.append("]")
            lines.append(f"private lemma ops{p}_c{ci}_ok : ops{p}_c{ci}.all (checkOpValid {p}) = true := by decide +kernel")
        lines.append(f"private def ops{p}L : List OpData := " + " ++ ".join(f"ops{p}_c{ci}" for ci in range(len(op_chunks))))
        lines.append(f"private lemma ops{p}_ok : ops{p}L.all (checkOpValid {p}) = true := by")
        lines.append(f"  change (" + " ++ ".join(f"ops{p}_c{ci}" for ci in range(len(op_chunks))) + f").all (checkOpValid {p}) = true")
        lines.append("  simp only [List.all_append, Bool.and_eq_true]")
        expr = f"ops{p}_c0_ok"
        for ci in range(1, len(op_chunks)):
            expr = f"⟨{expr}, ops{p}_c{ci}_ok⟩"
        lines.append(f"  exact {expr}")
        lines.append("")

        # Chunk states into batches of 120
        st_chunks: List[List[Dict]] = [pk.states[i:i + 120] for i in range(0, len(pk.states), 120)]
        for ci, ch in enumerate(st_chunks):
            lines.append(f"private def sts{p}_c{ci} : List StateData := [")
            lines.append(",\n".join("  " + ",".join(
                f"⟨({st['sigma'][0]},{st['sigma'][1]},{st['sigma'][2]}),{st['ops'][0]},{st['ops'][1]}⟩"
                for st in ch[j:j + 8]
            ) for j in range(0, len(ch), 8)))
            lines.append("]")
        lines.append(f"private def sts{p}L : List StateData := " + " ++ ".join(f"sts{p}_c{ci}" for ci in range(len(st_chunks))))
        for ci in range(len(st_chunks)):
            lines.append(f"private lemma sts{p}_c{ci}_ok : sts{p}_c{ci}.all (checkStateValid {p} ops{p}L) = true := by decide +kernel")
        lines.append(f"private lemma sts{p}_ok : sts{p}L.all (checkStateValid {p} ops{p}L) = true := by")
        lines.append(f"  change (" + " ++ ".join(f"sts{p}_c{ci}" for ci in range(len(st_chunks))) + f").all (checkStateValid {p} ops{p}L) = true")
        lines.append("  simp only [List.all_append, Bool.and_eq_true]")
        expr = f"sts{p}_c0_ok"
        for ci in range(1, len(st_chunks)):
            expr = f"⟨{expr}, sts{p}_c{ci}_ok⟩"
        lines.append(f"  exact {expr}")
        lines.append(f"private lemma sts{p}_comp : checkStatesCompleteFast {p} sts{p}L = true := by decide +kernel")
        lines.append(f"private lemma len{p}_eq : sts{p}L.length = {len(pk.states)} := by decide +kernel")
        lines.append("")

    # Escape masks (14 rows, chunked 2 rows per lemma)
    esc_masks: List[int] = cert["esc_masks"]
    arms = "\n".join(f"  | {i} => {m}" for i, m in enumerate(esc_masks))
    lines.append(f"private def escMask{p} (bi : ℕ) : ℕ :=\n  match bi with\n{arms}\n  | _ => 0")
    lines.append(f"private def checkEscRow{p} (bi : ℕ) : Bool :=")
    lines.append("  let bp := b14List.getD bi (0, 0)")
    lines.append(f"  (List.range {len(pk.ops)}).all fun opk =>")
    lines.append(f"    !(escMask{p} bi).testBit opk || checkOpEscapes {p} ops{p}L inWStar513 bp.1 bp.2 opk")
    row_pairs = [list(range(i, min(i + 2, 14))) for i in range(0, 14, 2)]
    for ci, rp in enumerate(row_pairs):
        rs = "[" + ",".join(str(x) for x in rp) + "]"
        lines.append(f"private lemma esc{p}_b{ci}_ok : ({rs} : List ℕ).all checkEscRow{p} = true := by decide +kernel")
    lines.append(f"private lemma esc{p}_ok {{bi : ℕ}} (hbi : bi < 14) : checkEscRow{p} bi = true := by")
    lines.append("  have h : bi ∈ [0,1] ∨ bi ∈ [2,3] ∨ bi ∈ [4,5] ∨ bi ∈ [6,7] ∨ bi ∈ [8,9] ∨ bi ∈ [10,11] ∨ bi ∈ [12,13] := by")
    lines.append("    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega")
    lines.append("  rcases h with h | h | h | h | h | h | h")
    for ci in range(len(row_pairs)):
        lines.append(f"  · exact List.all_eq_true.mp esc{p}_b{ci}_ok bi h")
    lines.append("")

    # Non-decoupled certs
    f2_list = cert["f2"]
    f3_list = cert["f3"]
    fr3_list = cert["fr3"]
    it1_list = cert["it1"]
    all_skip = [(c["s5"], c["s13"], c["sk"]) for c in f2_list + f3_list + fr3_list + it1_list]
    skip_s = "[" + ",".join(f"({a},{b},{k})" for a, b, k in all_skip) + "]"
    lines.append(f"private def skip{p} : List (ℕ × ℕ × ℕ) := {skip_s}")
    it1_keys = [(c["s5"], c["s13"], c["sk"]) for c in it1_list]
    avoid_s = "[" + ",".join(f"({a},{b},{k})" for a, b, k in it1_keys) + "]"
    if it1_list:
        lines.append(f"private def avoid{p} : List (ℕ × ℕ × ℕ) := {avoid_s}")

    # Per-row decoupled coverage check (14 super-fast lemmas)
    lines.append(f"private def checkDecRow{p} (bi : ℕ) : Bool :=")
    lines.append("  let bp := b14List.getD bi (0, 0)")
    lines.append(f"  (List.range {len(pk.states)}).all fun sk =>")
    lines.append(f"    let st := sts{p}L.getD sk zeroStateData")
    lines.append(f"    (escMask{p} bi).testBit st.op0 || (escMask{p} bi).testBit st.op1 || skip{p}.contains (bp.1, bp.2, sk)")
    lines.append(f"private lemma dec{p}_all_ok : (List.range 14).all checkDecRow{p} = true := by decide +kernel")
    lines.append("")

    # Emit f2 / f3 / fr3 / it1 defs & lemmas
    for idx, c in enumerate(f2_list):
        r2s = "[" + ",".join(f"({o1},{o2},{fmt_terms(ts)})" for o1, o2, ts in c["ref2"]) + "]"
        lines.append(f"private def f2_{p}_{idx} : Farkas2Cert := ⟨{c['s5']},{c['s13']},{c['sk']},{r2s}⟩")
        lines.append(f"private lemma f2_{p}_{idx}_ok : checkFarkas2 ops{p}L sts{p}L inWStar513 f2_{p}_{idx} = true := by decide +kernel")
    for idx, c in enumerate(f3_list):
        is_a5 = "true" if c["isA5"] else "false"
        s2s = "[" + ",".join(f"({o1},{o2})" for o1, o2 in c["surv2"]) + "]"
        r2s = "[" + ",".join(f"({o1},{o2},{fmt_terms(ts)})" for o1, o2, ts in c["ref2"]) + "]"
        r3s = "[" + ",".join(f"({o1},{o2},{ox},{fmt_terms(ts)})" for o1, o2, ox, ts in c["ref3"]) + "]"
        lines.append(f"private def f3_{p}_{idx} : Farkas3Cert := ⟨{c['s5']},{c['s13']},{c['sk']},{is_a5},{c['opX']},{s2s},{r2s},{r3s}⟩")
        lines.append(f"private lemma f3_{p}_{idx}_ok : checkFarkas3 ops{p}L sts{p}L inWStar513 f3_{p}_{idx} = true := by decide +kernel")
    for idx, c in enumerate(fr3_list):
        s2s = "[" + ",".join(f"({o1},{o2})" for o1, o2 in c["surv2"]) + "]"
        r2s = "[" + ",".join(f"({o1},{o2},{fmt_terms(ts)})" for o1, o2, ts in c["ref2"]) + "]"
        brs = "[" + ",".join(
            f"⟨{br['s3']},{br['opR']},[" + ",".join(f"({o1},{o2},{orx},{fmt_terms(ts)})" for o1, o2, orx, ts in br["ref3"]) + "]⟩"
            for br in c["branches"]
        ) + "]"
        lines.append(f"private def fr3_{p}_{idx} : FarkasR3Cert := ⟨{c['s5']},{c['s13']},{c['sk']},{s2s},{r2s},{brs}⟩")
        lines.append(f"private lemma fr3_{p}_{idx}_ok : checkFarkasR3 ops{p}L sts{p}L inWStar513 fr3_{p}_{idx} = true := by decide +kernel")
    for idx, c in enumerate(it1_list):
        lines.append(f"private def it1_{p}_{idx} : It1Cert := ⟨{c['s5']},{c['s13']},{c['sk']},{c['opk']}⟩")
        lines.append(f"private lemma it1_{p}_{idx}_ok : checkIt1Avoid {p} ops{p}L sts{p}L inWStar513 avoid{p} it1_{p}_{idx} = true := by decide +kernel")
    lines.append("")

    # Helper non-it1 theorem
    non_it1_list = f2_list + f3_list + fr3_list
    lines.append(f"private lemma k{p}_non_it1_sound {{s5 s13 sk : ℕ}} (hs5 : s5 < 15) (hs13 : s13 < 91) (hsk : sk < sts{p}L.length)")
    if it1_list:
        lines.append(f"    (hnot : (s5, s13, sk) ∉ avoid{p})")
    lines.append(f"    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n) (hresP : validResQ {p} (2 * (6 * n + 1)) = true)")
    lines.append("    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)")
    lines.append("    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))")
    lines.append("    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)")
    lines.append("    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma)")
    lines.append(f"    (hvk : canonProjIntP {p} v = (sts{p}L.getD sk zeroStateData).sigma) : Conjecture5At 3 n := by")
    lines.append("  have hwb := List.all_eq_true.mp (List.all_eq_true.mp wStar513_or_b14 s5 (List.mem_range.mpr hs5)) s13 (List.mem_range.mpr hs13)")
    lines.append("  simp only [Bool.or_eq_true, List.contains_iff_mem] at hwb")
    lines.append("  rcases hwb with hws | hbp")
    lines.append("  · exact wStar513_sound hs5 hs13 hws n v hvq hweyl hsph hv5 hv13")
    lines.append("  · obtain ⟨bi, hbi_lt, hbi_eq⟩ := List.getElem_of_mem hbp")
    lines.append("    have hbi14 : bi < 14 := by rw [show b14List.length = 14 by decide] at hbi_lt; exact hbi_lt")
    lines.append("    have hbpd : b14List.getD bi (0, 0) = (s5, s13) := by rw [List.getD_eq_getElem _ _ hbi_lt, hbi_eq]")
    lines.append(f"    have hdec := List.all_eq_true.mp (List.all_eq_true.mp dec{p}_all_ok bi (List.mem_range.mpr hbi14)) sk (List.mem_range.mpr (len{p}_eq ▸ hsk))")
    lines.append("    simp only [hbpd, Bool.or_eq_true, List.contains_iff_mem] at hdec")
    lines.append("    rcases hdec with (h0 | h1) | hskip")
    lines.append(f"    · have hesc := List.all_eq_true.mp (esc{p}_ok hbi14) (sts{p}L.getD sk zeroStateData).op0 (List.mem_range.mpr (by")
    lines.append(f"        have hm : sts{p}L.getD sk zeroStateData ∈ sts{p}L := by rw [List.getD_eq_getElem _ _ hsk]; exact List.getElem_mem hsk")
    lines.append(f"        have hr := List.all_eq_true.mp sts{p}_ok _ hm")
    lines.append("        simp only [checkStateValid, Bool.and_eq_true, decide_eq_true_eq] at hr")
    lines.append(f"        have hl : ops{p}L.length = {len(pk.ops)} := by decide +kernel")
    lines.append("        omega))")
    lines.append("      simp only [hbpd, h0, Bool.not_true, Bool.false_or] at hesc")
    lines.append(f"      exact killer_dec_sound (by decide) (by decide) (by decide) ops{p}_ok sts{p}_ok")
    lines.append("        (fun a b ha hb h' w hww hws h5' h13' => wStar513_sound ha hb h' n w hvq hww hws h5' h13')")
    lines.append("        hsk (by simp) hesc hvq hresP v hweyl hsph hv5 hv13 hvk")
    lines.append(f"    · have hesc := List.all_eq_true.mp (esc{p}_ok hbi14) (sts{p}L.getD sk zeroStateData).op1 (List.mem_range.mpr (by")
    lines.append(f"        have hm : sts{p}L.getD sk zeroStateData ∈ sts{p}L := by rw [List.getD_eq_getElem _ _ hsk]; exact List.getElem_mem hsk")
    lines.append(f"        have hr := List.all_eq_true.mp sts{p}_ok _ hm")
    lines.append("        simp only [checkStateValid, Bool.and_eq_true, decide_eq_true_eq] at hr")
    lines.append(f"        have hl : ops{p}L.length = {len(pk.ops)} := by decide +kernel")
    lines.append("        omega))")
    lines.append("      simp only [hbpd, h1, Bool.not_true, Bool.false_or] at hesc")
    lines.append(f"      exact killer_dec_sound (by decide) (by decide) (by decide) ops{p}_ok sts{p}_ok")
    lines.append("        (fun a b ha hb h' w hww hws h5' h13' => wStar513_sound ha hb h' n w hvq hww hws h5' h13')")
    lines.append("        hsk (by simp) hesc hvq hresP v hweyl hsph hv5 hv13 hvk")
    if not all_skip:
        lines.append(f"    · simp [skip{p}] at hskip")
    else:
        lines.append(f"    · simp only [skip{p}, List.mem_cons, List.not_mem_nil, or_false] at hskip")
        n_all = len(all_skip)
        if n_all > 1:
            pat = " | ".join(f"hk{k}" for k in range(n_all))
            lines.append(f"      rcases hskip with {pat}")
        # Dispatch each case
        ci_global = 0
        for idx, c in enumerate(f2_list):
            lines.append(f"      · rcases Prod.mk.inj hk{ci_global} with ⟨rfl, ht⟩; rcases Prod.mk.inj ht with ⟨rfl, rfl⟩")
            lines.append(f"        exact killer_f2_sound (by decide) (by decide) (by decide) ops{p}_ok sts{p}_ok")
            lines.append(f"          (fun a b ha hb h' w hww hws h5' h13' => wStar513_sound ha hb h' n w hvq hww hws h5' h13') f2_{p}_{idx}_ok hvq hresP v hweyl hsph hv5 hv13 hvk")
            ci_global += 1
        for idx, c in enumerate(f3_list):
            lines.append(f"      · rcases Prod.mk.inj hk{ci_global} with ⟨rfl, ht⟩; rcases Prod.mk.inj ht with ⟨rfl, rfl⟩")
            lines.append(f"        exact killer_f3_sound (by decide) (by decide) (by decide) ops{p}_ok sts{p}_ok")
            lines.append(f"          (fun a b ha hb h' w hww hws h5' h13' => wStar513_sound ha hb h' n w hvq hww hws h5' h13') f3_{p}_{idx}_ok hvq hresP v hweyl hsph hv5 hv13 hvk")
            ci_global += 1
        for idx, c in enumerate(fr3_list):
            lines.append(f"      · rcases Prod.mk.inj hk{ci_global} with ⟨rfl, ht⟩; rcases Prod.mk.inj ht with ⟨rfl, rfl⟩")
            lines.append(f"        exact killer_fr3_sound (by decide) (by decide) (by decide) ops{p}_ok sts{p}_ok")
            lines.append(f"          (fun a b ha hb h' w hww hws h5' h13' => wStar513_sound ha hb h' n w hvq hww hws h5' h13') fr3_{p}_{idx}_ok hvq hresP v hweyl hsph hv5 hv13 hvk")
            ci_global += 1
        for idx, c in enumerate(it1_list):
            lines.append(f"      · rcases Prod.mk.inj hk{ci_global} with ⟨rfl, ht⟩; rcases Prod.mk.inj ht with ⟨rfl, rfl⟩")
            lines.append(f"        exact absurd (by simp [avoid{p}] : ({c['s5']}, {c['s13']}, {c['sk']}) ∈ avoid{p}) hnot")
            ci_global += 1
    lines.append("")

    # Public killerP_sound theorem
    lines.append(f"theorem killer{p}_sound (n : ℕ) (hvq : stateValid513 n) (hresP : validResQ {p} (2 * (6 * n + 1)) = true) :")
    lines.append("    Conjecture5At 3 n := by")
    lines.append("  obtain ⟨s0, t0, u0, hsph0⟩ := sum_three_squares_of_two_mul_odd (6 * n + 1) (by omega)")
    lines.append("  obtain ⟨oi, _, hwo⟩ := exists_weyl_o3z (s0, t0, u0)")
    lines.append("  let v := matApply (o3zMat oi) (s0, t0, u0)")
    lines.append("  have hvs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1) := by")
    lines.append("    have : s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = 2 * (6 * (n : ℤ) + 1) := by exact_mod_cast hsph0.symm")
    lines.append("    exact hwo.2.2.2.trans this")
    lines.append("  have hv5 := findStateIdxList_sound (p := 5) (by decide) states5_completeFast v (stateValid513_res (Or.inr (Or.inl rfl)) hvq v hvs)")
    lines.append("  have hv13 := findStateIdxList_sound (p := 13) (by decide) states13_completeFast v (stateValid513_res (Or.inr (Or.inr rfl)) hvq v hvs)")
    lines.append(f"  have hvk := findStateIdxList_sound (p := {p}) (by decide) sts{p}_comp v (sphere_res_of_mod (by decide) v hvs hresP)")
    lines.append("  set s5 := findStateIdxList states5List (canonProjIntP 5 v)")
    lines.append("  set s13 := findStateIdxList states13List (canonProjIntP 13 v)")
    lines.append(f"  set sk := findStateIdxList sts{p}L (canonProjIntP {p} v)")
    if not it1_list:
        lines.append(f"  exact k{p}_non_it1_sound (len5_eq ▸ hv5.1) (len13_eq ▸ hv13.1) hvk.1 n v hvq hresP ⟨hwo.1, hwo.2.1, hwo.2.2.1⟩ hvs hv5.2 hv13.2 hvk.2")
    else:
        lines.append(f"  by_cases hav : (s5, s13, sk) ∈ avoid{p}")
        lines.append(f"  · simp only [avoid{p}, List.mem_cons, List.not_mem_nil, or_false] at hav")
        pat = " | ".join(f"ha{k}" for k in range(len(it1_list)))
        lines.append(f"    rcases hav with {pat}")
        for idx, c in enumerate(it1_list):
            lines.append(f"    · rcases Prod.mk.inj ha{idx} with ⟨hs5e, ht⟩; rcases Prod.mk.inj ht with ⟨hs13e, hske⟩")
            lines.append(f"      exact killer_it1_sound (by decide) (by decide) (by decide) ops{p}_ok sts{p}_ok sts{p}_comp")
            lines.append("        (fun a b ha hb h' w hww hws h5' h13' => wStar513_sound ha hb h' n w hvq hww hws h5' h13')")
            lines.append("        (fun a b k ha hb hk hna w hww hws h5' h13' hk' => k29_non_it1_sound ha hb hk hna n w hvq hresP hww hws h5' h13' hk')")
            lines.append(f"        it1_{p}_{idx}_ok hvq hresP v ⟨hwo.1, hwo.2.1, hwo.2.2.1⟩ hvs (by dsimp only [it1_{p}_{idx}]; exact hs5e ▸ hv5.2) (by dsimp only [it1_{p}_{idx}]; exact hs13e ▸ hv13.2) (by dsimp only [it1_{p}_{idx}]; exact hske ▸ hvk.2)")
        lines.append(f"  · exact k{p}_non_it1_sound (len5_eq ▸ hv5.1) (len13_eq ▸ hv13.1) hvk.1 hav n v hvq hresP ⟨hwo.1, hwo.2.1, hwo.2.2.1⟩ hvs hv5.2 hv13.2 hvk.2")
    lines.append("")
    lines.append("end OeisA160324.SplitWalk513")
    lines.append("")
    write_lf(PROOFS_DIR / f"{mod_name}.lean", "\n".join(lines))


def main() -> None:
    parser = argparse.ArgumentParser(description="Self-contained Phase 11 (v10.0) Lean & JSON generator")
    parser.add_argument("--cache", type=Path, default=None, help="Optional JSON cache path for W4/W*/B14 (defaults to in-memory)")
    parser.add_argument("--skip-emp", action="store_true", help="Skip 10k-prime empirical check")
    args = parser.parse_args()

    t0 = time.perf_counter()
    pd3 = p8a.PrimeData(3)
    pd5 = p8a.PrimeData(5)
    pd13 = p8a.PrimeData(13)
    assert len(pd3.states) == 6 and len(pd5.states) == 15 and len(pd13.states) == 91
    eng = p8a.Mod36Engine(pd3)

    # Sanity-check exact state order matches canonProjList p (proj_points_mod p)
    for pd in (pd3, pd5, pd13):
        expected = [list(s) for s in base.proj_points_mod(pd.p) if base.norm_sq_mod(s, pd.p) != 0 and base.legendre(-base.norm_sq_mod(s, pd.p), pd.p) == 1]
        assert [s["sigma"] for s in pd.states] == expected, f"State order mismatch for p={pd.p}"

    print("[1/5] Solving {5, 13} 4tri W_4 slots (1,365 pairs)...")
    t1 = time.perf_counter()
    w4_set: Set[Tuple[int, int]] = set()
    w4_entries = []
    tot_m12 = 0
    tot_r3 = 0
    zero_r3_slots = 0
    for s5 in range(len(pd5.states)):
        for s13 in range(len(pd13.states)):
            coupled = p8a.build_coupled_pair(pd5, s5, pd13, s13)
            slots = []
            ok_all = True
            cm = cr = cz = 0
            for tri in TRIS_4:
                ok, m12, r3 = solve_slot_codes(eng, coupled, tri, max_unc_lift=48)
                if not ok:
                    ok_all = False
                    break
                slots.append((m12, r3))
                cm += len(m12)
                cr += len(r3)
                if not r3:
                    cz += 1
            if ok_all:
                w4_set.add((s5, s13))
                w4_entries.append((s5, s13, slots))
                tot_m12 += cm
                tot_r3 += cr
                zero_r3_slots += cz
    print(f"  W_4 = {len(w4_set)}/1365, slots={len(w4_entries)*4} ({zero_r3_slots} zero-R3), m12={tot_m12}, r3={tot_r3} ({time.perf_counter() - t1:.2f}s)")
    assert len(w4_set) == 1270

    print("[2/5] Running {T5, T13, R3} avalanche W_4 -> W*...")
    w_star, hops = run_avalanche_entries(pd5, pd13, pd3, w4_set)
    b14 = sorted((s5, s13) for s5 in range(15) for s13 in range(91) if (s5, s13) not in w_star)
    print(f"  W* = {len(w_star)}/1365, hops={[len(h) for h in hops]}, B_14 = {len(b14)}")
    assert len(w_star) == 1351 and len(b14) == 14

    if args.cache is not None:
        args.cache.parent.mkdir(parents=True, exist_ok=True)
        write_lf(args.cache, json.dumps({"w4": sorted(list(x) for x in w4_set), "w_star": sorted(list(x) for x in w_star), "b14": [list(x) for x in b14]}))

    print("[3/5] Extracting killer-prime certificates (p in {7, 29, 37, 41})...")
    killer_pds: Dict[int, p8a.PrimeData] = {}
    killer_certs: Dict[int, Dict] = {}
    for p in KILLER_PRIMES:
        tp = time.perf_counter()
        pk = p8a.PrimeData(p)
        expected = [list(s) for s in base.proj_points_mod(p) if base.norm_sq_mod(s, p) != 0 and base.legendre(-base.norm_sq_mod(s, p), p) == 1]
        assert [s["sigma"] for s in pk.states] == expected, f"State order mismatch for p={p}"
        cert = extract_killer_certs(pd5, pd13, pd3, pk, w_star, b14)
        killer_pds[p] = pk
        killer_certs[p] = cert
        print(f"  p={p:2d}: dec={cert['decoupled']}/{cert['total_triples']} f2={len(cert['f2'])} f3={len(cert['f3'])} fr3={len(cert['fr3'])} it1={len(cert['it1'])} surv={cert['surviving']} ({time.perf_counter() - tp:.2f}s)")
        assert cert["surviving"] == 0

    emp = {"checked": 0, "failures": 0}
    if not args.skip_emp:
        print("[4/5] Running 10,000-prime empirical spot-check...")
        res_map = {p: set(p8a.split_residues(p)) for p in ([5, 13] + KILLER_PRIMES)}
        emp = empirical_10k_primes_check(res_map)
        print(f"  checked={emp['checked']}, failures={emp['failures']}, max_prime={emp['max_prime']}")
        assert emp["failures"] == 0

    print("[5/5] Emitting 18 Lean data/killer modules + sanitized JSON certificate...")
    shard_names = emit_w4_shards(w4_entries)
    emit_wstar(shard_names, w4_set, hops, w_star, b14)
    for p in KILLER_PRIMES:
        emit_killer(killer_pds[p], killer_certs[p], b14)

    res_map_all = {p: p8a.split_residues(p) for p in ([5, 13] + KILLER_PRIMES)}
    Q = 5 * 13 * 7 * 29 * 37 * 41
    phi = 4 * 12 * 6 * 28 * 36 * 40
    nat_num = 2 * 6 * (7 * 29 * 37 * 41 - 4 * 15 * 19 * 21)
    cop_num = 2 * 6 * (6 * 28 * 36 * 40 - 3 * 14 * 18 * 20)
    assert Fraction(nat_num, Q) == Fraction(37452, 219965)
    assert Fraction(cop_num, phi) == Fraction(15, 64)

    json_out = {
        "problem": "OeisA160324.phase11_split_walk_5_13_killers_7_29_37_41",
        "base_primes": [5, 13],
        "killer_primes": KILLER_PRIMES,
        "split_residues": {str(p): res_map_all[p] for p in ([5, 13] + KILLER_PRIMES)},
        "crt_modulus": Q,
        "nat_density_num": 37452,
        "nat_density_den": 219965,
        "prime_density_num": 15,
        "prime_density_den": 64,
        "w4_stats": {
            "states_covered": len(w4_set),
            "total_states": 1365,
            "total_slots": len(w4_entries) * 4,
            "zero_r3_slots": zero_r3_slots,
            "total_m12_mats": tot_m12,
            "total_r3_mats": tot_r3,
            "num_shards": NUM_SHARDS,
        },
        "w_star_size": len(w_star),
        "hop_sizes": [len(h) for h in hops],
        "b14": [list(x) for x in b14],
        "killers": {
            str(p): {
                "num_ops": killer_certs[p]["num_ops"],
                "num_states": killer_certs[p]["num_states"],
                "total_triples": killer_certs[p]["total_triples"],
                "decoupled": killer_certs[p]["decoupled"],
                "f2": len(killer_certs[p]["f2"]),
                "f3": len(killer_certs[p]["f3"]),
                "fr3": len(killer_certs[p]["fr3"]),
                "it1": len(killer_certs[p]["it1"]),
                "surviving": killer_certs[p]["surviving"],
                "ops_mats": [op["mat"] for op in killer_pds[p].ops],
            }
            for p in KILLER_PRIMES
        },
        "empirical_10k_primes": emp,
        "elapsed_sec": round(time.perf_counter() - t0, 2),
    }
    write_lf(CERT_PATH, json.dumps(json_out, indent=2) + "\n")
    print(f"DONE in {time.perf_counter() - t0:.2f}s -> {CERT_PATH.name}")


if __name__ == "__main__":
    main()
