# Walkthrough: OEIS A160324 Conjectures 1–5, Legendre, Cauchy Polygonal, Dickson Regularity, RegularForm123, `{5, 13}` Split-Prime Walk (`17.026%` of `ℕ`), and Conjecture 2 for All `m ≥ 4` (`v10.1`, Phases 1–11)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`, ORCID: `0009-0004-6461-3938`)  
**Repository:** <https://github.com/yongkahfai/Conjecture-A160324>  
**Zenodo Concept DOI:** <https://doi.org/10.5281/zenodo.25709353>

For the bilingual (English / 简体中文) whitepaper (`v10.1`), research chronicle, standalone Reservoir-ready classical package ([`lean-classical-number-theory`](https://github.com/yongkahfai/lean-classical-number-theory), `v0.2.1`, Concept DOI [`10.5281/zenodo.25778091`](https://doi.org/10.5281/zenodo.25778091)), and classical packaging reference plan, see:
- [docs/WHITEPAPER_A160324_BILINGUAL.md](docs/WHITEPAPER_A160324_BILINGUAL.md) (`v10.1`)
- [docs/WHITEPAPER_A160324_BILINGUAL.tex](docs/WHITEPAPER_A160324_BILINGUAL.tex) (`v10.1`)
- [docs/WHITEPAPER_A160324_BILINGUAL.pdf](docs/WHITEPAPER_A160324_BILINGUAL.pdf) (`v10.1`)
- [docs/Chronological Research.md](docs/Chronological%20Research.md)
- [docs/MATHLIB4_STACKED_PR_PLAN.md](docs/MATHLIB4_STACKED_PR_PLAN.md)

---

## 1. Exact Line Counts (LF / `wc -l`) & Proof Inventory (`v10.1`)

- **Upstream target:** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`).
- **All 49 core proof modules (`proofs/*.lean`, 100% `sorry`-free and `native_decide`-free):**

| Module | Exact LF Lines | Bytes | Audited Theorems | Phase |
| :--- | ---: | ---: | ---: | :---: |
| [proofs/GaussEureka.lean](proofs/GaussEureka.lean) | 1,010 | 51,077 | 2 | 1 |
| [proofs/OeisA160324_Target1.lean](proofs/OeisA160324_Target1.lean) | 355 | 14,446 | 12 | 1 |
| [proofs/OeisA160324_Quadratic.lean](proofs/OeisA160324_Quadratic.lean) | 641 | 34,571 | 5 | 2 |
| [proofs/OeisA160324_SuperQuadratic.lean](proofs/OeisA160324_SuperQuadratic.lean) | 1,115 | 61,478 | 15 | 3 |
| [proofs/OeisA160324_SquareDivisors.lean](proofs/OeisA160324_SquareDivisors.lean) | 1,959 | 104,119 | 18 | 4 |
| [proofs/LegendreThreeSquares.lean](proofs/LegendreThreeSquares.lean) | 351 | 17,807 | 4 | 5 |
| [proofs/OeisA160324_MultiLayer.lean](proofs/OeisA160324_MultiLayer.lean) | 1,657 | 94,826 | 23 | 5 |
| [proofs/CauchyPolygonal.lean](proofs/CauchyPolygonal.lean) | 683 | 37,451 | 7 | 6 |
| [proofs/OeisA160324_EllipsoidAndC3.lean](proofs/OeisA160324_EllipsoidAndC3.lean) | 761 | 38,876 | 17 | 6 |
| [proofs/OeisA160324_OnePercentDensity.lean](proofs/OeisA160324_OnePercentDensity.lean) | 2,390 | 748,103 | 11 | 7a |
| [proofs/OeisA160324_M5PositiveDensity.lean](proofs/OeisA160324_M5PositiveDensity.lean) | 815 | 72,704 | 3 | 7b |
| [proofs/DicksonRegular2510.lean](proofs/DicksonRegular2510.lean) | 1,111 | 56,684 | 2 | 7c |
| [proofs/OeisA160324_M4PositiveDensity.lean](proofs/OeisA160324_M4PositiveDensity.lean) | 646 | 47,640 | 5 | 7c |
| [proofs/OeisA160324_Conjecture2M5Complete.lean](proofs/OeisA160324_Conjecture2M5Complete.lean) | 1,422 | 135,451 | 5 | 7d |
| [proofs/OeisA160324_SplitWalkCore.lean](proofs/OeisA160324_SplitWalkCore.lean) | 1,897 | 136,394 | 2 | 8 |
| [proofs/OeisA160324_SplitWalkW4_S1.lean](proofs/OeisA160324_SplitWalkW4_S1.lean) | 276 | 76,059 | *(via `SplitWalk5713`)* | 8 |
| [proofs/OeisA160324_SplitWalkW4_S2.lean](proofs/OeisA160324_SplitWalkW4_S2.lean) | 276 | 78,615 | *(via `SplitWalk5713`)* | 8 |
| [proofs/OeisA160324_SplitWalkW4_S3.lean](proofs/OeisA160324_SplitWalkW4_S3.lean) | 276 | 78,971 | *(via `SplitWalk5713`)* | 8 |
| [proofs/OeisA160324_SplitWalkW4_S4.lean](proofs/OeisA160324_SplitWalkW4_S4.lean) | 275 | 77,576 | *(via `SplitWalk5713`)* | 8 |
| [proofs/OeisA160324_SplitWalk5713.lean](proofs/OeisA160324_SplitWalk5713.lean) | 1,093 | 86,761 | 3 | 8 |
| [proofs/OeisA160324_Conjecture2AllLargeM.lean](proofs/OeisA160324_Conjecture2AllLargeM.lean) | 1,406 | 85,769 | 5 | 9A |
| [proofs/RegularForm123.lean](proofs/RegularForm123.lean) | 1,203 | 61,637 | 2 | 9B |
| [proofs/OeisA160324_Conjecture2M6M7Complete.lean](proofs/OeisA160324_Conjecture2M6M7Complete.lean) | 1,780 | 154,577 | 5 | 9B |
| [proofs/RegularForm123_ThreeMulOdd.lean](proofs/RegularForm123_ThreeMulOdd.lean) | 332 | 15,637 | 1 | 10 |
| [proofs/OeisA160324_Conjecture2M4Base_S1.lean](proofs/OeisA160324_Conjecture2M4Base_S1.lean) | 577 | 130,528 | *(via `Conjecture2M4Complete`)* | 10 |
| [proofs/OeisA160324_Conjecture2M4Base_S2.lean](proofs/OeisA160324_Conjecture2M4Base_S2.lean) | 541 | 128,382 | *(via `Conjecture2M4Complete`)* | 10 |
| [proofs/OeisA160324_Conjecture2M4Base_S3.lean](proofs/OeisA160324_Conjecture2M4Base_S3.lean) | 541 | 128,378 | *(via `Conjecture2M4Complete`)* | 10 |
| [proofs/OeisA160324_Conjecture2M4Base_S4.lean](proofs/OeisA160324_Conjecture2M4Base_S4.lean) | 521 | 122,847 | *(via `Conjecture2M4Complete`)* | 10 |
| [proofs/OeisA160324_Conjecture2M4Complete.lean](proofs/OeisA160324_Conjecture2M4Complete.lean) | 867 | 42,656 | 5 | 10 |
| [proofs/OeisA160324_SplitWalk513Core.lean](proofs/OeisA160324_SplitWalk513Core.lean) | 2,041 | 131,806 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S1.lean](proofs/OeisA160324_SplitWalk513W4_S1.lean) | 277 | 74,597 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S2.lean](proofs/OeisA160324_SplitWalk513W4_S2.lean) | 277 | 75,164 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S3.lean](proofs/OeisA160324_SplitWalk513W4_S3.lean) | 277 | 76,312 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S4.lean](proofs/OeisA160324_SplitWalk513W4_S4.lean) | 277 | 78,331 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S5.lean](proofs/OeisA160324_SplitWalk513W4_S5.lean) | 277 | 79,895 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S6.lean](proofs/OeisA160324_SplitWalk513W4_S6.lean) | 277 | 76,388 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S7.lean](proofs/OeisA160324_SplitWalk513W4_S7.lean) | 277 | 75,588 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S8.lean](proofs/OeisA160324_SplitWalk513W4_S8.lean) | 277 | 77,820 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S9.lean](proofs/OeisA160324_SplitWalk513W4_S9.lean) | 277 | 77,783 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S10.lean](proofs/OeisA160324_SplitWalk513W4_S10.lean) | 276 | 75,509 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S11.lean](proofs/OeisA160324_SplitWalk513W4_S11.lean) | 276 | 76,148 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S12.lean](proofs/OeisA160324_SplitWalk513W4_S12.lean) | 276 | 77,504 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513W4_S13.lean](proofs/OeisA160324_SplitWalk513W4_S13.lean) | 276 | 78,312 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513WStar.lean](proofs/OeisA160324_SplitWalk513WStar.lean) | 364 | 18,809 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513_K7.lean](proofs/OeisA160324_SplitWalk513_K7.lean) | 124 | 6,980 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513_K29.lean](proofs/OeisA160324_SplitWalk513_K29.lean) | 341 | 58,225 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513_K37.lean](proofs/OeisA160324_SplitWalk513_K37.lean) | 321 | 64,180 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513_K41.lean](proofs/OeisA160324_SplitWalk513_K41.lean) | 344 | 70,447 | *(via `SplitWalk513_7_29_37_41`)* | 11 |
| [proofs/OeisA160324_SplitWalk513_7_29_37_41.lean](proofs/OeisA160324_SplitWalk513_7_29_37_41.lean) | 527 | 31,720 | 5 | 11 |
| **Total (49 proof modules)** | **34,436** | **4,301,538** | **157** | **1–11** |

- **Archived standalone classical snapshots (NOT in `lakefile.toml`; deduplicated package published at [`lean-classical-number-theory`](https://github.com/yongkahfai/lean-classical-number-theory), `v0.2.1`, Concept DOI [`10.5281/zenodo.25778091`](https://doi.org/10.5281/zenodo.25778091)):**
  - [artifacts/SumThreeSquares_MathlibPR.lean](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines, `80,313` B)
  - [artifacts/CauchyPolygonal_MathlibPR.lean](artifacts/CauchyPolygonal_MathlibPR.lean) (`2,258` lines, `117,994` B)

---

## 2. Phase 7–11 (`v6.0`–`v10.1`) Audited Theorems (`54` New; `157` Total)

All 103 Phases 1–6 theorems remain unchanged and audited in [scripts/check_axioms.lean](scripts/check_axioms.lean). The 54 Phase 7–11 theorems are:

| Module | Theorem / Lemma | Phase |
| :--- | :--- | :---: |
| `OnePercentDensity` | `conjecture1_pos_density_23`, `25`, `29`, `37`, `41`, `47`, `59` (7 theorems) | 7a |
| `OnePercentDensity` | `conjecture1_of_dvd_union_one_percent` (`L13`) | 7a |
| `OnePercentDensity` | `conjecture5_m3_of_dvd_union_one_percent` | 7a |
| `OnePercentDensity` | `conjecture1_bonf2_gt_one_percent` (`≈ 1.01318% > 1/100`) | 7a |
| `OnePercentDensity` | `conjecture3_le_100` (`1 ≤ k ≤ 100`, `max_n = 14,696`; `checkAllCert` for `31 ≤ k ≤ 100`) | 7a |
| `M5PositiveDensity` | `conjecture5_m5_pos_density_299` (`89401k + 61090`, density `1/299²`) | 7b |
| `M5PositiveDensity` | `conjecture4_m5_pos_density_299`, `conjecture2_m5_pos_density_299` | 7b |
| `DicksonRegular2510` | `genus_2_5_10_represents_diag` | 7c |
| `DicksonRegular2510` | `dickson_2_5_10_of_mod_40` (`M % 8 = 7, M % 5 = 2`) | 7c |
| `M4PositiveDensity` | `m4_regular_ellipsoid_int`, `m4_of_regular_cone` | 7c |
| `M4PositiveDensity` | `conjecture5_m4_pos_density_1309` (`1713481k + 671113`, density `1/1309²`) | 7c |
| `M4PositiveDensity` | `conjecture4_m4_pos_density_1309`, `conjecture2_m4_pos_density_1309` | 7c |
| `Conjecture2M5Complete` | `poly9_add_poly10_surj_mod_89401` (Hensel lift mod `13² × 23²`) | 7d |
| `Conjecture2M5Complete` | `conjecture2_m5_all_nat` (`∀ n : ℕ, Conjecture2At 5 n`) | 7d |
| `Conjecture2M5Complete` | `pell_orthogonal_sphere_identity` (`m = 2w² + v²`) | 7d |
| `Conjecture2M5Complete` | `m7_orthogonal_sphere_int`, `m7_sphere_exists` | 7d |
| `SplitWalkCore` | `m3_of_two_wall_cone`, `SplitWalk5713.tangent_line_sound` | 8 |
| `SplitWalk5713` | `conjecture5_m3_split_5_7_13` (`36/455 ≈ 7.912%`, `r = 0`) | 8 |
| `SplitWalk5713` | `conjecture1_split_5_7_13` (`36/455 ≈ 7.912%`, `12.5%` of primes `6n + 1`) | 8 |
| `SplitWalk5713` | `conjecture1_infinitely_many_primes` (Dirichlet `r₀ = 73 mod 2730`) | 8 |
| `Conjecture2AllLargeM` | `symmetric_pairing_pair` (`p_{m+1+i} + p_{2m-i} = (3m-3)T + 2x`) | 9A |
| `Conjecture2AllLargeM` | `conjecture2_large_ge_13` (`n ≥ 650(3m-3)`) | 9A |
| `Conjecture2AllLargeM` | `conjecture2_all_m_ge_20`, `conjecture2_all_m_ge_8`, `conjecture2_m5_and_all_ge_8` | 9A |
| `RegularForm123` | `genus_1_2_3_represents_diag`, `regular_1_2_3_of_mod_24` (`M % 24 = 11`) | 9B |
| `Conjecture2M6M7Complete` | `subtriple_8_10_11_pos_density_11951` (`142826401k + 82323549`) | 9B |
| `Conjecture2M6M7Complete` | `poly9_add_poly12_surj_mod_142826401` (Hensel lift mod `17² × 19² × 37²`) | 9B |
| `Conjecture2M6M7Complete` | `conjecture2_m6_all_nat`, `conjecture2_m7_all_nat`, `conjecture2_all_m_ge_5` | 9B |
| `RegularForm123_ThreeMulOdd` | `regular_1_2_3_of_three_mul_odd` (`U² + 2W² + 3V² = 3m₀`, odd `m₀`) | 10 |
| `Conjecture2M4Complete` | `subtriple_5_6_8_pos_density_125` (`15625k + 7812`), `poly7_surj_mod_15625` | 10 |
| `Conjecture2M4Complete` | `conjecture2_m4_all_nat`, **`conjecture2_all_m_ge_4`**, **`conjecture2_iff_conjecture1`** | 10 |
| `SplitWalk513_7_29_37_41` | `conjecture5_m3_split_5_13_killers_7_29_37_41` (`r = 0`, zero square-divisor hypothesis) | 11 |
| `SplitWalk513_7_29_37_41` | **`conjecture1_split_5_13_killers_7_29_37_41`** (`0 < a n`), `conjecture2_m3_split_5_13_killers_7_29_37_41` | 11 |
| `SplitWalk513_7_29_37_41` | **`conjecture1_split_5_13_nat_density`** (`37452 / 219965 > 17 / 100 ≈ 17.0263%`) | 11 |
| `SplitWalk513_7_29_37_41` | **`conjecture1_split_5_13_prime_density`** (`15 / 64 = 23.4375%`) | 11 |

---

## 3. Verification & Archival Release Gates (`v10.1`)

- `lakefile.toml` (`version = "10.1.0"`): per-library `moreLeanArgs = ["-DwarningAsError=true"]` on all 49 `proofs/` libraries only (never globally, never on `Challenge` or `Solution`).
- `.github/workflows/lean_ci.yml`: `timeout-minutes: 120`, job-level `shell: bash`, and `set -euo pipefail` in every bash step (including the piped `#print axioms` audit with exact `157`-theorem count check), covering all 49 proof modules + `Challenge` + `Solution` + both standalone PR snapshots + `#print axioms` + `pytest`.
- `scripts/verify_lean.ps1 -ChangedOnly` (and `-Full` mode): `[1/4]` comment-stripped forbidden-token audit across all 49 proof modules, `[2/4–3/4]` cached parallel `lake build` with `-DwarningAsError=true`, `[4/4]` 157-theorem `#print axioms` audit (`propext`, `Classical.choice`, `Quot.sound` only).
- Palomar-compatible comparator bundle (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`): **18 flagship declarations**, adding `conjecture1_split_5_13_killers_7_29_37_41`, `conjecture1_split_5_13_nat_density`, and `conjecture1_split_5_13_prime_density` (replacing `conjecture1_split_5_7_13`, which stays audited in `proofs/`). The earlier `v5.0.0` Palomar submission was withdrawn and `google-deepmind/formal-conjectures#12029` closed; this repository is archived independently on GitHub/Zenodo. Note: `Challenge.lean` contains 18 intentional statement-only `sorry` stubs for `lake comparator`; `proofs/*.lean` and `Solution.lean` have zero `sorry`.
- `formalization.yaml` (`v0.4`, `source-based` mode): passes `check-jsonschema` against `v0.4.schema.json`.
- `pytest -v scripts/verify_witnesses.py`: **`12 passed`** (includes `test_phase11_split_walk_513_certificate`).
- **Scope & Prior-Work Status:** `conjecture2_all_m_ge_4` and `conjecture2_iff_conjecture1` provide an **independent Lean 4 formal proof** with standard axioms only (their proofs depend on real and complex analysis through Mathlib's Dirichlet and Minkowski theorems). Only the 3D Hermite and genus-reduction lemmas of `DicksonRegular2510` and `RegularForm123` avoid real analysis; the representation theorems in those modules and in `RegularForm123_ThreeMulOdd` use Dirichlet's theorem (see [README.md](README.md#analytic-dependencies), which also lists earlier formalizations of the classical theorems). `DicksonRegular2510` and `RegularForm123` are congruence-class representation theorems (`M % 8 = 7, M % 5 = 2`; `M % 24 = 11` and `3 * m0` with odd `m0`). Unrestricted `conjecture1`, `conjecture2` (order `m = 3`), `conjecture3`, and `conjecture4` remain open; unrestricted **`conjecture5`** was **disproved in Lean 4 at `m = 33`** (`lefttosolve2/open-math-agents#15250`, Nov 28, 2026; `google-deepmind/formal-conjectures#10965`, approved Dec 23, 2026), while our `m = 3, 4, 5` positive-density progressions remain valid partial results.

---

## 4. Computational Verification Certificates (Phases 1–11, `18` Files)

1. **Phases 1–2:** `colab_deep_verification.json` (`27,000,017` pairs, `0` counterexamples, `4.16 s`); `window_coverage_summary_colab.json` (`N_tri(m) = 2m + 1`, `1.63 s`); `window_coverage_summary.json`; `bounded_witnesses_smoke.json`.
2. **Phase 3:** `colab_superquadratic_recon.json` (`7,140` canonical triples, `0` violations, `1.693 s`).
3. **Phase 4:** `colab_phase4_sqdiv_recon.json` (`9,667,737` sphere checks, `295,059` square-divisor triples, `0` failures, `41.198 s`).
4. **Phase 5:** `colab_phase5_multilayer_recon.json` (`1,470` `R₃` triples, `0.34733%` 6-modulus union, `10.184 s`).
5. **Phase 6:** `colab_phase6_recon.json` (291-node Cauchy chain, `m = 4` `d = 61` lift, `m = 5` sphere `0 / 1,550,036` failures, `5.947 s`).
6. **Phase 7a:** `colab_phase7_recon.json` (`10.89 s`): `L13` zero-recursion Bonferroni lower bound `1.01318%` (`1,047` matrices, `0` failures over `k ≤ 10,000`), `conjecture3` witnesses `k ∈ [1..100]` (`max_n = 14,696`).
7. **Phase 7b:** `colab_phase7b_m5_probe.json` (`4.01 s`): `m = 5` `d = 299` `4tri` cover (`[97, 98, 97, 96]` = `388` matrices, `0` failures over `k ≤ 10,000`).
8. **Phase 7c:** `colab_phase7c_m4_probe.json` (`16.38 s`): `m = 4` regular ellipsoid `2X² + 5Y² + 10Z²`, full `O(2,5,10)` cover at `Δ = 1309` (`[20, 17, 18, 18, 17, 16, 18, 16]` = `140` matrices, `384/384` classes, `0` failures over `k ≤ 10,000`).
9. **Phase 7d:** `colab_phase8_mysteries.json`: local obstruction scan for `conjecture5` across `m, q ∈ [2, 120]` (`0` obstructed `m` found — **caveat:** this checked single-modulus congruence obstructions only, correctly finding none at `m = 33`, whereas the Lean 4 disproof of Conjecture 5 at `m = 33` relies on an inert-prime odd-multiplicity obstruction on `v² + 2u²` norms), split-prime `m = 3` probe, and `conjecture4` boundary diagnostics.
10. **Phase 8:** `phase8_split_walk_5713.json` (`377,652` B): `{5, 7, 13}` `38,220/38,220` closure (`W_4 = 391`, Layer 2 `→ 409`, Layer 3 `→ 420`) and `10,000 / 10,000` qualifying primes `6n + 1` (`0` failures).
11. **Phase 8A.1:** `phase8a_split_expand_recon.json` (`15,497` B, `167.14 s`): Route A1 (`{5, 13}` `4tri`, `1,351/1,365`), `{5, 11, 13}`, and Route A2 (`{13, 17}`, `~50.2 min` CI projection) read-only diagnostics.
12. **Phase 8B.1:** `colab_phase8b_m4_complete.json` (`32,229` B, `21.99 s`): `O(2, 5, 10; p)` Hecke operator audit (`p ∈ {3, 7, 11, 13, 17, 19, 23, 37, 41, 43}`), phantom census (`7` nonneg / `31` interior), and `8`-vs-`48` symmetry-deficit pivot diagnostics.
13. **Phase 9B:** `phase9b_m67_recon.json` (`24,633` B, `3.937 s`): shared `(8, 10, 11)` regular ellipsoid `X² + 2Y² + 3Z² = 144n + 227`, maximal-order reduced `O(1, 2, 3)` `4tri` cover at `D = 11,951 = 17 × 19 × 37` (`[24, 24, 24, 24]` = `96` matrices, `288/288` classes, `0/10,000` failures), `500/500` Ankeny `det = 6` + mod-3 invariant checks, and smooth 2-variable Hensel lifting at `q ∈ {17, 19, 37}`.
14. **Phase 10:** `phase10_m4_c2_recon.json` (`46,236` B, `2.559 s`): `(5, 6, 8)` signed ellipsoid `U² + 2W² + 3V² = 6N + 3`, `D = 125` `16tri` cover (`128` matrices = `[8] × 16`, `96` non-radical CRT classes, `5,001/5,001` real-seed checks), `499/499` unified mod-`24m₀` Ankeny `3m₀` checks, `p₇` bijections mod `5², 5⁴, 5⁶`, and base-witness bounds `[1,118..79,239]` (`78,122` entries, `max_x = 230`, `max_y = 199`, `max_w = 29`, `8` small exceptions).
15. **Phase 11:** `phase11_split_walk_513.json` (`30,712` B, `37.03 s`): `{5, 13}` `4tri` mod-36 base (`W_4 = 1,270/1,365`, `5,080` slots / `4,068` zero-`R₃`, `110,685` m12 + `3,942` r3 mats across `13` shards), 4-hop avalanche (`W* = 1,351/1,365`, `hops = [40, 25, 10, 6]`, `B_14 = 14`), killer primes `{7, 29, 37, 41}` (`28,378` triples, `25` non-decoupled = `50` Farkas certs + `5` Wave-1 `it1`, `surv = 0`), exact densities `37,452 / 219,965 ≈ 17.0263%` of `ℕ` and `15 / 64 = 23.4375%` of coprime/prime `6n + 1`, and `10,000 / 10,000` qualifying primes (`max_prime = 1,094,407`, `0` failures).
