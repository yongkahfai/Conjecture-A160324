# Walkthrough: OEIS A160324 Conjectures 1–5, Legendre, Cauchy Polygonal, Dickson Regularity, and `{5, 7, 13}` Split-Prime Walk (`v7.0`, Phases 1–8)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`, ORCID: `0009-0004-6461-3938`)  
**Repository:** <https://github.com/yongkahfai/Conjecture-A160324>  
**Zenodo DOI:** <https://doi.org/10.5281/zenodo.25709354>

For the bilingual (English / 简体中文) monograph (`v7.0`), research chronicle, standalone Reservoir-ready classical package ([`lean-classical-number-theory`](https://github.com/yongkahfai/lean-classical-number-theory), `v0.1.0`, DOI [`10.5281/zenodo.25778092`](https://doi.org/10.5281/zenodo.25778092)), and classical packaging reference plan, see:
- [docs/WHITEPAPER_A160324_BILINGUAL.md](docs/WHITEPAPER_A160324_BILINGUAL.md) (`v7.0`)
- [docs/WHITEPAPER_A160324_BILINGUAL.tex](docs/WHITEPAPER_A160324_BILINGUAL.tex) (`v7.0`)
- [docs/WHITEPAPER_A160324_BILINGUAL.pdf](docs/WHITEPAPER_A160324_BILINGUAL.pdf) (`v7.0`)
- [docs/Chronological Research.md](docs/Chronological%20Research.md)
- [docs/MATHLIB4_STACKED_PR_PLAN.md](docs/MATHLIB4_STACKED_PR_PLAN.md)

---

## 1. Exact Line Counts (LF / `wc -l`) & Proof Inventory (`v7.0`)

- **Upstream target:** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`).
- **All 20 core proof modules (`proofs/*.lean`, 100% `sorry`-free and `native_decide`-free):**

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
| **Total (20 proof modules)** | **19,009** | **2,049,609** | **134** | **1–8** |

- **Archived standalone classical snapshots (NOT in `lakefile.toml`; deduplicated real-free package published at [`lean-classical-number-theory`](https://github.com/yongkahfai/lean-classical-number-theory), `v0.1.0`, DOI [`10.5281/zenodo.25778092`](https://doi.org/10.5281/zenodo.25778092)):**
  - [artifacts/SumThreeSquares_MathlibPR.lean](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines, `80,313` B)
  - [artifacts/CauchyPolygonal_MathlibPR.lean](artifacts/CauchyPolygonal_MathlibPR.lean) (`2,258` lines, `117,994` B)

---

## 2. Phase 7–8 (`v6.0`–`v7.0`) Audited Theorems (`31` New; `134` Total)

All 103 Phases 1–6 theorems remain unchanged and audited in [scripts/check_axioms.lean](scripts/check_axioms.lean). The 31 Phase 7–8 theorems are:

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

---

## 3. Verification & Palomar Release Gates (`v7.0`)

- `lakefile.toml` (`version = "7.0.0"`): per-library `moreLeanArgs = ["-DwarningAsError=true"]` on all 20 `proofs/` libraries only (never globally, never on `Challenge`).
- `scripts/verify_lean.ps1 -ChangedOnly` (and `-Full` mode): `[1/4]` comment-stripped forbidden-token audit across all 20 proof modules, `[2/4–3/4]` cached parallel `lake build` with `-DwarningAsError=true`, `[4/4]` 134-theorem `#print axioms` audit (`propext`, `Classical.choice`, `Quot.sound` only).
- Palomar bundle (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`): **16 flagship declarations** verified with `compare_transitive_v7.lean` (`mismatches=0`, zero synthesized `._proof_*` / `._match_*` helpers) and direct `#print axioms` on `Solution`. Note: `Challenge.lean` contains intentional statement-only `sorry` stubs for Palomar `lake comparator`; `proofs/*.lean` and `Solution.lean` have zero `sorry`.
- `formalization.yaml` (`v0.4`, `source-based` mode): passes `check-jsonschema` against `v0.4.schema.json`.
- `pytest -v scripts/verify_witnesses.py`: **`9 passed`** (includes `test_phase8_split_walk_5713_certificate`).

---

## 4. Computational Verification Certificates (Phases 1–8B, `15` Files)

1. **Phases 1–2:** `colab_deep_verification.json` (`27,000,017` pairs, `0` counterexamples, `4.16 s`); `window_coverage_summary_colab.json` (`N_tri(m) = 2m + 1`, `1.63 s`); `window_coverage_summary.json`; `bounded_witnesses_smoke.json`.
2. **Phase 3:** `colab_superquadratic_recon.json` (`7,140` canonical triples, `0` violations, `1.693 s`).
3. **Phase 4:** `colab_phase4_sqdiv_recon.json` (`9,667,737` sphere checks, `295,059` square-divisor triples, `0` failures, `41.198 s`).
4. **Phase 5:** `colab_phase5_multilayer_recon.json` (`1,470` `R₃` triples, `0.34733%` 6-modulus union, `10.184 s`).
5. **Phase 6:** `colab_phase6_recon.json` (291-node Cauchy chain, `m = 4` `d = 61` lift, `m = 5` sphere `0 / 1,550,036` failures, `5.947 s`).
6. **Phase 7a:** `colab_phase7_recon.json` (`10.89 s`): `L13` zero-recursion Bonferroni lower bound `1.01318%` (`1,047` matrices, `0` failures over `k ≤ 10,000`), `conjecture3` witnesses `k ∈ [1..100]` (`max_n = 14,696`).
7. **Phase 7b:** `colab_phase7b_m5_probe.json` (`4.01 s`): `m = 5` `d = 299` `4tri` cover (`[97, 98, 97, 96]` = `388` matrices, `0` failures over `k ≤ 10,000`).
8. **Phase 7c:** `colab_phase7c_m4_probe.json` (`16.38 s`): `m = 4` regular ellipsoid `2X² + 5Y² + 10Z²`, full `O(2,5,10)` cover at `Δ = 1309` (`[20, 17, 18, 18, 17, 16, 18, 16]` = `140` matrices, `384/384` classes, `0` failures over `k ≤ 10,000`).
9. **Phase 7d:** `colab_phase8_mysteries.json`: local obstruction scan for `conjecture5` across `m, q ∈ [2, 120]` (`0` obstructed `m` found), split-prime `m = 3` probe, and `conjecture4` boundary diagnostics.
10. **Phase 8:** `phase8_split_walk_5713.json` (`377,652` B): `{5, 7, 13}` `38,220/38,220` closure (`W_4 = 391`, Layer 2 `→ 409`, Layer 3 `→ 420`) and `10,000 / 10,000` qualifying primes `6n + 1` (`0` failures).
11. **Phase 8A.1:** `phase8a_split_expand_recon.json` (`15,497` B, `167.14 s`): Route A1 (`{5, 13}` `4tri`, `1,351/1,365`), `{5, 11, 13}`, and Route A2 (`{13, 17}`, `~50.2 min` CI projection) read-only diagnostics.
12. **Phase 8B.1:** `colab_phase8b_m4_complete.json` (`32,229` B, `21.99 s`): `O(2, 5, 10; p)` Hecke operator audit (`p ∈ {3, 7, 11, 13, 17, 19, 23, 37, 41, 43}`), phantom census (`7` nonneg / `31` interior), and `8`-vs-`48` symmetry-deficit pivot diagnostics.
