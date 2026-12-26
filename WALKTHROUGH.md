# Walkthrough: OEIS A160324 Conjecture 4 & Conjecture 2 (`v3.0`, Phases 1–4)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Repository:** <https://github.com/yongkahfai/Conjecture-A160324>

For the full bilingual (English / 简体中文) formal-mathematics paper (`v3.0`), see:
- [docs/WHITEPAPER_A160324_BILINGUAL.pdf](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
- [docs/WHITEPAPER_A160324_BILINGUAL.md](docs/WHITEPAPER_A160324_BILINGUAL.md)
- [docs/WHITEPAPER_A160324_BILINGUAL.tex](docs/WHITEPAPER_A160324_BILINGUAL.tex)

> **Exact Scope & Honesty Statement**
> - **Formally proved (zero `sorry`, zero `native_decide`, standard Lean axioms only, 48 audited theorems across 4,965 lines):**
>   1. **Gauss's Eureka Theorem** from scratch in Lean 4 (Ankeny 1957; absent from Mathlib4 `v4.36.0` / `v4.38.0-rc2`).
>   2. **Phase 2 Quadratic Regime:** `∀ m > 2, ∀ n ≤ m * (m + 1)` for both `conjecture4` and `conjecture2`.
>   3. **Phase 3 (`v2.0`) Extensions:** 6-permutation covering (`canonical_covers_of_six_perm`), mod-3 triangular splitting (`tri_split_mod3`), `conjecture4_beyond_quadratic` (`n ≤ m * (m + 2)`), `conjecture4_tight_interval` (`r ≤ m - 4`), cubic `conjecture2_cubic` (`∀ m ≥ 12, n ≤ m ^ 3 / 4`), unbounded bands, and three exact `m = 3` quadratic families.
>   4. **Phase 4 (`v3.0`) Extensions (`proofs/OeisA160324_SquareDivisors.lean`, 1,860 lines):**
>      - `m = 3` orthogonal octant sphere bijection (`m3_orthogonal_sphere_int`, `m3_of_orthogonal_cone`) and direct Ankeny even-sphere theorem (`sum_three_squares_of_two_mul_odd`).
>      - Unconditional positive-density arithmetic progressions for `m = 3` via pure kernel `decide`: `conjecture4_m3_pos_density_49` (`2401k + 400`, density `1/2401`, 22 matrices, 0-split) and `conjecture4_m3_pos_density_35` (`1225k + 204`, density `1/1225`, 19+17 matrices, 2-way split), plus `Conjecture2At 3` corollaries (combined union density `≈ 0.1216%`).
>      - Forced square divisors `exists_remainder_dvd_sq` for odd `d` coprime to `(m-1)m(m+1)` and `m ≥ d² + 2`.
>      - Polygonal buffer-squaring engine: `conjecture2_buffer_extend`, `conjecture4_slack2_interval` (`r ≤ m - 5`), **`conjecture2_quintic`** (`∀ m ≥ 40, ∀ n ≤ m ^ 5 / 32`), `eureka_step_overlap_general`, and super-polynomial **`conjecture2_degree_tower`** (`∀ t m n, max 128 (16 * (4 * t + 10)^2) ≤ m → n ≤ 32 * m * (m / 64)^(2^t)`).
> - **Still open in mathematics:** Unrestricted `conjecture4` (`n > m * (m + 2)`), unrestricted `conjecture2` (fixed `m`, arbitrarily large `n`), and `m = 3` for large squarefree `6n + 1`.

---

## 1. Zero-Regression Baseline & Upstream Target

- **Upstream target:** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`, 9,117/9,117 Mathlib4 cache files).
- **Immutable `v2.0` `.lean` modules (100% untouched, verified via `git diff`):**
  - [proofs/GaussEureka.lean](proofs/GaussEureka.lean) (1,006 lines)
  - [proofs/OeisA160324_Target1.lean](proofs/OeisA160324_Target1.lean) (351 lines)
  - [proofs/OeisA160324_Quadratic.lean](proofs/OeisA160324_Quadratic.lean) (637 lines)
  - [proofs/OeisA160324_SuperQuadratic.lean](proofs/OeisA160324_SuperQuadratic.lean) (1,111 lines)
- **Additive Phase 4 (`v3.0`) `.lean` module:**
  - [proofs/OeisA160324_SquareDivisors.lean](proofs/OeisA160324_SquareDivisors.lean) (1,860 lines)

---

## 2. Lean 4 Verification (`scripts/verify_lean.ps1`) & 48-Theorem `#print axioms` Audit

Run: `powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1` → **`ALL LEAN CHECKS PASSED.`**
- `[1/4]` Comment-stripped forbidden-token scan across all 5 modules: **OK: none found.**
- `[2/4]` `lake build FormalConjectures.OEIS.«160324»`: **18,863 jobs succeeded.**
- `[3/4]` Compile all 5 modules with `-DwarningAsError=true` to `proofs/.olean/*.olean`: **zero errors, zero warnings.**
- `[4/4]` `#print axioms` audit via [scripts/check_axioms.lean](scripts/check_axioms.lean): **all 48 theorems use standard axioms only.**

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
| `SquareDivisors` | **`conjecture4_m3_pos_density_49`** (`2401k+400`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | **`conjecture4_m3_pos_density_35`** (`1225k+204`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_m3_pos_density_49` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_m3_pos_density_35` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `exists_remainder_dvd_sq` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_buffer_extend` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture4_slack2_interval` (`r ≤ m-5`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | **`conjecture2_quintic`** (`∀ m ≥ 40, n ≤ m^5/32`) | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `eureka_step_overlap_general` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | **`conjecture2_degree_tower`** (`Ω(m^(2^t+1))`) | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Exact Python Verification (`pytest`)

- [scripts/verify_witnesses.py](scripts/verify_witnesses.py) → **`5 passed in 0.35s`**
  - `bounded_witnesses_smoke.json` (484 exact witnesses)
  - `window_coverage_summary.json` schema
  - `colab_superquadratic_recon.json` schema & exact witness checks (`7,140` triples / `0` violations)
  - `colab_phase4_sqdiv_recon.json` schema, exact `Rᵀ R = d² I₃`, ray positivity, `288/288` mod-12 coverage, forced square-divisor checks, and quintic/tower invariants

---

## 4. Google Colab Verification Runs

1. **Deep Sieve (`certificates/colab_deep_verification.json`, 4.16 s):** **27,000,017** `(m, n)` pairs across `m ∈ [3..100]`, **0 counterexamples**.
2. **Ordered Coverage (`certificates/window_coverage_summary_colab.json`, 1.63 s):** `N_tri(m) = 2m + 1` for every tested `m ∈ [3..50]`.
3. **Phase 3 Reconnaissance (`certificates/colab_superquadratic_recon.json`, 1.693 s):** `7,140` canonical triples / `0` violations; full multi-layer union coverage for all 17 `m ∈ [4..120]`.
4. **Phase 4 Reconnaissance (`certificates/colab_phase4_sqdiv_recon.json`, 40.685 s):**
   - Probe 1 (`m = 3`): **`9,667,737`** orthogonal sphere bijection checks (`0` failures, `0` missing `n ∈ [0, 100,000]`); `d = 49` 0-split cover (`22` matrices, `288/288`, `0` fails on `k ≤ 10,000`); `d = 35` 2-way split cover (`19 + 17 = 36` matrices, `288/288` each, `0` fails on `k ≤ 10,000`); combined density `≈ 0.1216%`.
   - Probe 2 (`m ≥ 4`): `59` `(m, d)` pairs / **`295,059`** forced square-divisor triples (`0` failures).
   - Probe 3 (`conjecture2`): `t = 2` fails only `Q ∈ {1, 2}`; `U_2(m) ≥ m^5 / 32` holds from `m = 30` onward (all `m ≥ 40` pass); tower invariants `t ∈ [1..4]` (degrees `3, 5, 9, 17`) all `true`.
