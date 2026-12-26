# Walkthrough: OEIS A160324 Conjectures 1, 2, & 4 (`v4.0`, Phases 1–5)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Repository:** <https://github.com/yongkahfai/Conjecture-A160324>

For the self-contained bilingual (English / 简体中文) archival monograph (`v4.0`), see:
- [docs/WHITEPAPER_A160324_BILINGUAL.pdf](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
- [docs/WHITEPAPER_A160324_BILINGUAL.md](docs/WHITEPAPER_A160324_BILINGUAL.md)
- [docs/WHITEPAPER_A160324_BILINGUAL.tex](docs/WHITEPAPER_A160324_BILINGUAL.tex)

> **Exact Scope & Honesty Statement**
> - **Formally proved (zero `sorry`, zero `native_decide`, default `maxHeartbeats`, standard Lean axioms only, 79 audited theorems across 7,088 exact LF/`wc -l` lines):**
>   1. **Complete Legendre Three-Square Theorem & Gauss's Eureka Theorem:** `GaussEureka.lean` (`1,010` lines, `N ≡ 3 (mod 8)`), `sum_three_squares_of_two_mul_odd` (`2M` for odd `M`), and Phase 5 `LegendreThreeSquares.lean` (`351` lines, `N ≡ 1, 5 (mod 8)` direct Ankeny Gram matrix, `4^a(8b+7)` necessity, and full `legendre_sum_three_squares_iff` / `legendre_sum_three_squares_int_iff`). Extracted into the standalone Mathlib4 PR candidate `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines).
>   2. **Phases 2–3 (`Target1` `355`, `Quadratic` `641`, `SuperQuadratic` `1,115` lines):** quadratic regime `n ≤ m * (m + 1)`, 6-permutation covering, `tri_split_mod3`, `conjecture4_beyond_quadratic` (`n ≤ m * (m + 2)`), `conjecture4_tight_interval` (`r ≤ m - 4`), cubic `conjecture2_cubic` (`∀ m ≥ 12, n ≤ m ^ 3 / 4`), unbounded bands, and three exact `m = 3` quadratic families.
>   3. **Phase 4 (`SquareDivisors`, `1,959` lines):** `m = 3` orthogonal octant sphere bijection, positive-density APs `d = 49` (`2401k+400`) and `d = 35` (`1225k+204`) bridged directly to `conjecture1` (`≈ 0.1216%`), forced square divisors `exists_remainder_dvd_sq` (`m ≥ d² + 2`), `conjecture2_quintic` (`∀ m ≥ 40, n ≤ m ^ 5 / 32`), and `conjecture2_degree_tower` (`32 * m * (m / 64)^(2^t)`).
>   4. **Phase 5 (`v4.0`, `OeisA160324_MultiLayer.lean`, `1,657` lines):**
>      - `rot3_tri_balance`, `skew_layer_bridged_by_neighbors`, and **`conjecture4_beyond_quadratic_v4`** (`∀ m > 2, ∀ n ≤ m * (m + 3), Conjecture4At m n`).
>      - **`conjecture2_cubic_sharpened`** (`∀ m ≥ 14, ∀ n ≤ m ^ 3, Conjecture2At m n`, 4× sharper than `m^3 / 4`) and **`conjecture2_degree_tower_sharpened`** (`∀ t m n, max 128 (16 * (4 * t + 10)^2) ≤ m → n ≤ 4 * m * (m / 8) ^ (2 ^ t) → Conjecture2At m n`, `8^(2^t - 1)×` stronger than `v3.1`).
>      - Generic `Mod12Mat` rotation-cover engine (`conjecture{1,4}_of_rotation_cover_{0,2}split`), pure kernel `decide` covers for `d ∈ {31, 43, 53, 55}`, **`conjecture1_of_dvd_union_phase5`**, and **`conjecture1_union_density_gt_quarter_percent`**: exact rational union density **`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400`** across `{49, 35, 31, 43, 53, 55}`.
> - **Still open in mathematics:** Unrestricted `conjecture4` (`n > m * (m + 3)`), unrestricted `conjecture2` (fixed `m`, arbitrarily large `n`), and unrestricted `conjecture1` (`m = 3` for large squarefree `6n + 1`).

---

## 1. Exact Line Counts (LF / `wc -l`) & Zero-Regression Baseline

- **Upstream target:** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`).
- **Immutable `v3.1` `.lean` modules (100% byte-identical to `main`, verified via `git diff main`):**
  - [proofs/GaussEureka.lean](proofs/GaussEureka.lean) (`1,010` lines)
  - [proofs/OeisA160324_Target1.lean](proofs/OeisA160324_Target1.lean) (`355` lines)
  - [proofs/OeisA160324_Quadratic.lean](proofs/OeisA160324_Quadratic.lean) (`641` lines)
  - [proofs/OeisA160324_SuperQuadratic.lean](proofs/OeisA160324_SuperQuadratic.lean) (`1,115` lines)
  - [proofs/OeisA160324_SquareDivisors.lean](proofs/OeisA160324_SquareDivisors.lean) (`1,959` lines)
  - *Subtotal (5 immutable `v3.1` modules after Lean `v4.36.0` `module`-header port):* **`5,080` lines**
- **Additive Phase 5 (`v4.0`) `.lean` modules:**
  - [proofs/LegendreThreeSquares.lean](proofs/LegendreThreeSquares.lean) (`351` lines)
  - [proofs/OeisA160324_MultiLayer.lean](proofs/OeisA160324_MultiLayer.lean) (`1,657` lines)
- **Total Lean 4 proof suite (7 modules):** **`7,088` lines** (exact LF count matching `wc -l`).
- **Standalone Mathlib4 PR artifact (not in `lakefile.toml`):** [artifacts/SumThreeSquares_MathlibPR.lean](artifacts/SumThreeSquares_MathlibPR.lean) (`1,564` lines).

---

## 2. Lean 4 Verification (`scripts/verify_lean.ps1`) & 79-Theorem `#print axioms` Audit

Run: `powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1` → **`ALL LEAN CHECKS PASSED.`**
- `[1/4]` Comment-stripped forbidden-token scan across all 7 modules: **OK: none found.**
- `[2/4]` `lake build FormalConjectures.OEIS.«160324»`: **OK (18,863 jobs).**
- `[3/4]` Compile all 7 modules with `-DwarningAsError=true`: **zero errors, zero warnings.**
- `[4/4]` `#print axioms` audit via [scripts/check_axioms.lean](scripts/check_axioms.lean): **all 79 theorems use standard axioms only.**
- Root `lake build` across all 7 proof libs + `Challenge` + `Solution`: **Build completed successfully (18,278 jobs).**
- Standalone `lake env lean -DwarningAsError=true artifacts/SumThreeSquares_MathlibPR.lean`: **exit code 0** (zero warnings, all 7 main theorems strictly in `[propext, Classical.choice, Quot.sound]`).

| Module | Theorem / Lemma | Axioms |
| :--- | :--- | :--- |
| `GaussEureka` | `sum_three_squares_of_mod_eight_eq_three` | `[propext, Classical.choice, Quot.sound]` |
| `GaussEureka` | `gauss_eureka` | `[propext, Classical.choice, Quot.sound]` |
| `Target1` | `three_polygonal_decomp` | `[propext, Quot.sound]` |
| `Target1` | `completing_the_square_int` | `[propext, Classical.choice, Quot.sound]` |
| `Target1` | `weighted_three_squares_int` | `[propext, Classical.choice, Quot.sound]` |
| `Target1` | `overlap_covers_interval` | `[propext, Quot.sound]` |
| `Target1` | `overlap_covers_all_residues` | `[propext, Quot.sound]` |
| `Target1` | `conjecture4_le_two_mul` | `[propext, Quot.sound]` |
| `Target1` | `conjecture4_m3_le_40` | `[propext]` |
| `Target1` | `conjecture4_m4_le_40` | `[propext]` |
| `Target1` | `conjecture2At_of_conjecture4At` | `[propext, Classical.choice, Quot.sound]` |
| `Target1` | `conjecture2_le_two_mul` | `[propext, Classical.choice, Quot.sound]` |
| `Target1` | `conjecture2_m3_le_40` | `[propext, Classical.choice, Quot.sound]` |
| `Target1` | `conjecture2_m4_le_40` | `[propext, Classical.choice, Quot.sound]` |
| `Quadratic` | `gauss_eureka_canonical` | `[propext, Classical.choice, Quot.sound]` |
| `Quadratic` | `eureka_step_overlap` | `[propext, Classical.choice, Quot.sound]` |
| `Quadratic` | `conjecture4_le_three_mul_add_three` | `[propext, Quot.sound]` |
| `Quadratic` | `conjecture4_quadratic` | `[propext, Classical.choice, Quot.sound]` |
| `Quadratic` | `conjecture2_quadratic` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `canonical_covers_of_six_perm` | `[propext, Quot.sound]` |
| `SuperQuadratic` | `tri_split_mod3` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `gauss_eureka_nonskew` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_beyond_quadratic` (`n ≤ m*(m+2)`) | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `eureka_step_overlap_tight` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_tight_interval` (`r ≤ m-4`) | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_cubic_exact` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_cubic` (`∀ m ≥ 12, n ≤ m^3/4`) | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_infinite_bands` | `[propext, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_infinite_bands` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_unbounded` | `[propext, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_unbounded` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_m3_nine_mul_sq_add_one` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_m3_three_mul_sq_sub` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_m3_diagonal` | `[propext, Quot.sound]` |
| `SquareDivisors` | `m3_orthogonal_sphere_int` | `[propext, Quot.sound]` |
| `SquareDivisors` | `m3_of_orthogonal_cone` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `sum_three_squares_of_two_mul_odd` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `euler_rot_norm_sq` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture4_m3_pos_density_49` (`2401k+400`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture4_m3_pos_density_35` (`1225k+204`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_m3_pos_density_49` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_m3_pos_density_35` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `exists_remainder_dvd_sq` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_buffer_extend` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture4_slack2_interval` (`r ≤ m-5`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_quintic` (`∀ m ≥ 40, n ≤ m^5/32`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `eureka_step_overlap_general` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_degree_tower` (`32*m*(m/64)^(2^t)`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_exists_of_conjecture4At_three` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_of_conjecture4At_three` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_pos_density_49` (`0 < a (2401k+400)`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_pos_density_35` (`0 < a (1225k+204)`) | `[propext, Classical.choice, Quot.sound]` |
| `LegendreThreeSquares` | **`sum_three_squares_of_mod_eight_eq_one_or_five`** | `[propext, Classical.choice, Quot.sound]` |
| `LegendreThreeSquares` | `not_sum_three_squares_of_four_pow_mul_eight_add_seven` | `[propext, Classical.choice, Quot.sound]` |
| `LegendreThreeSquares` | `legendre_sum_three_squares_int_iff` | `[propext, Classical.choice, Quot.sound]` |
| `LegendreThreeSquares` | **`legendre_sum_three_squares_iff`** | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `rot3_tri_balance` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `skew_layer_bridged_by_neighbors` | `[propext, Quot.sound]` |
| `MultiLayer` | **`conjecture4_beyond_quadratic_v4`** (`n ≤ m*(m+3)`) | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | **`conjecture2_cubic_sharpened`** (`∀ m ≥ 14, n ≤ m^3`) | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | **`conjecture2_degree_tower_sharpened`** (`4*m*(m/8)^(2^t)`) | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_of_rotation_cover_0split` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_of_rotation_cover_2split` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_of_rotation_cover_0split` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_of_rotation_cover_2split` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_m3_pos_density_31` (`961k+160`) | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_m3_pos_density_43` (`1849k+308`) | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_m3_pos_density_53` (`2809k+468`) | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_m3_pos_density_55` (`3025k+504`) | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture2_m3_pos_density_31` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture2_m3_pos_density_43` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture2_m3_pos_density_53` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture2_m3_pos_density_55` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_pos_density_31` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_pos_density_43` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_pos_density_53` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_pos_density_55` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | **`conjecture1_of_dvd_union_phase5`** | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | **`conjecture1_union_density_gt_quarter_percent`** (`> 1/400`) | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Exact Python Verification (`pytest`)

- [scripts/verify_witnesses.py](scripts/verify_witnesses.py) → **`6 passed in 0.28s`**
  - Covers smoke witnesses (`484`), window coverage summary, Phase 3 recon (`7,140` triples / `0` violations), Phase 4 recon (`d = 49, 35`, timer sanity), and Phase 5 recon (`d = 31, 43, 53, 55` exact `Rᵀ R = d² I₃`, ray positivity, `288/288` mod-12 coverage, exact rational inclusion-exclusion density `> 1/400`, and Probe 1 invariants).

---

## 4. Google Colab Verification Runs (Phases 1–5)

1. **Deep Sieve (`certificates/colab_deep_verification.json`, `4.16 s`):** **27,000,017** `(m, n)` pairs across `m ∈ [3..100]`, **0 counterexamples**.
2. **Ordered Coverage (`certificates/window_coverage_summary_colab.json`, `1.63 s`):** `N_tri(m) = 2m + 1` for every tested `m ∈ [3..50]`.
3. **Phase 3 Reconnaissance (`certificates/colab_superquadratic_recon.json`, `1.693 s`):** `7,140` canonical triples / `0` violations.
4. **Phase 4 Reconnaissance (`certificates/colab_phase4_sqdiv_recon.json`, `41.198 s`):** `9,667,737` sphere bijection checks (`0` failures); `d = 49` (`22` matrices) & `d = 35` (`19+17` matrices); `295,059` square-divisor triples (`0` failures).
5. **Phase 5 Reconnaissance (`certificates/colab_phase5_multilayer_recon.json`, `10.184 s`):**
   - Probe 1 (`4.406 s`): `1,470` `R₃` triples (`0` strict failures, `max_spread_ratio = 1.0`, `min_r3_ok_over_m_ge_12 = 1.8378`); multi-layer union `0` gaps under `2.0 * m²` (`min_ratio = 2.0001`); tight union `≥ 2.0259 * m²`; sharpened tower `4 * m * (m / 8)^(2^t)` passes `t ∈ [0..5]`.
   - Probe 2 (`5.773 s`): scanned `{25, 29, 31, 37, 41, 43, 53}` and `{55, 65, 77, 85, 91, 95, 115, 119}` (0/2/4-way Weyl splits); selected `[31, 43, 53, 55]` (`2split [23,23]`, `2split [23,20]`, `2split [19,17]`, `0split [22]`, `0` failures for `k ∈ [0..10,000]`). Combined with `[49, 35]`: **`65409522221 / 18832103971373 ≈ 0.34733%`**.
