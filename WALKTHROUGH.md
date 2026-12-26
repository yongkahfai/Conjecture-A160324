# Walkthrough: OEIS A160324 Conjecture 4 & Conjecture 2 (`v2.0`, Phases 1–3)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Repository:** <https://github.com/yongkahfai/Conjecture-A160324>

For the full bilingual (English / 简体中文) formal-mathematics paper (`v2.0`), see:
- [docs/WHITEPAPER_A160324_BILINGUAL.pdf](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
- [docs/WHITEPAPER_A160324_BILINGUAL.md](docs/WHITEPAPER_A160324_BILINGUAL.md)
- [docs/WHITEPAPER_A160324_BILINGUAL.tex](docs/WHITEPAPER_A160324_BILINGUAL.tex)

> **Exact Scope & Honesty Statement**
> - **Formally proved (zero `sorry`, zero `native_decide`, standard Lean axioms only, 34 audited theorems across 3,105 lines):**
>   1. **Gauss's Eureka Theorem** from scratch in Lean 4 (Ankeny 1957; absent from Mathlib4 `v4.36.0` / `v4.38.0-rc2`).
>   2. **Phase 2 Quadratic Regime:** `∀ m > 2, ∀ n ≤ m * (m + 1)` for both `conjecture4` and `conjecture2`.
>   3. **Phase 3 (`v2.0`) Extensions:**
>      - Exact 6-permutation adjacent-spread covering (`canonical_covers_of_six_perm`, spread up to `2 * (m - 2)`).
>      - Mod-3 triangular splitting (`tri_split_mod3`, `gauss_eureka_nonskew`) and **`conjecture4_beyond_quadratic`** (`∀ m > 2, ∀ n ≤ m * (m + 2)`).
>      - Tightened `r ≤ m - 4` overlap (`eureka_step_overlap_tight`) & interval `[2m + 3, m * (m - 1)]` (`m ≥ 5`).
>      - Unconditional **cubic `Ω(m³)` regime for `conjecture2`** (`conjecture2_cubic_exact` and `conjecture2_cubic`: `∀ m ≥ 12, ∀ n ≤ m ^ 3 / 4`).
>      - Explicit **unbounded (`n → ∞`) infinite families** for both conjectures plus three exact zero-remainder `m = 3` families (`9k^2 + 1`, `3k^2 - k`, `9 * tri k + 3k`).
> - **Still open in mathematics:** Unrestricted `conjecture4` (`n > m * (m + 2)`), unrestricted `conjecture2` (`n > m^3 / 4`), and `m = 3` for large squarefree `6n + 1`.

---

## 1. Zero-Regression Baseline & Upstream Target

- **Upstream target:** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`, 9,117/9,117 Mathlib4 cache files).
- **Phase 1–2 `.lean` modules (100% untouched, verified via `git diff`):**
  - [proofs/GaussEureka.lean](proofs/GaussEureka.lean) (1,006 lines)
  - [proofs/OeisA160324_Target1.lean](proofs/OeisA160324_Target1.lean) (351 lines)
  - [proofs/OeisA160324_Quadratic.lean](proofs/OeisA160324_Quadratic.lean) (637 lines)
- **Phase 3 `.lean` module:**
  - [proofs/OeisA160324_SuperQuadratic.lean](proofs/OeisA160324_SuperQuadratic.lean) (1,111 lines)

---

## 2. Lean 4 Verification (`scripts/verify_lean.ps1`) & 34-Theorem `#print axioms` Audit

Run: `powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1` → **`ALL LEAN CHECKS PASSED.`**
- `[1/4]` Comment-stripped forbidden-token scan across all 4 modules: **OK: none found.**
- `[2/4]` `lake build FormalConjectures.OEIS.«160324»`: **18,863 jobs succeeded.**
- `[3/4]` Compile all 4 modules with `-DwarningAsError=true` to `proofs/.olean/*.olean`: **zero errors, zero warnings.**
- `[4/4]` `#print axioms` audit via [scripts/check_axioms.lean](scripts/check_axioms.lean): **all 34 theorems use standard axioms only.**

| Module | Theorem / Lemma | Axioms |
| :--- | :--- | :--- |
| `GaussEureka` | `sum_three_squares_of_mod_eight_eq_three` | `[propext, Classical.choice, Quot.sound]` |
| `GaussEureka` | `gauss_eureka` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Target1` | `three_polygonal_decomp` | `[propext, Quot.sound]` |
| `OeisA160324_Target1` | `completing_the_square_int` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Target1` | `weighted_three_squares_int` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Target1` | `overlap_covers_interval` | `[propext, Quot.sound]` |
| `OeisA160324_Target1` | `overlap_covers_all_residues` | `[propext, Quot.sound]` |
| `OeisA160324_Target1` | `conjecture4_le_two_mul` | `[propext, Quot.sound]` |
| `OeisA160324_Target1` | `conjecture4_m3_le_40` | `[propext]` |
| `OeisA160324_Target1` | `conjecture4_m4_le_40` | `[propext]` |
| `OeisA160324_Target1` | `conjecture2At_of_conjecture4At` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Target1` | `conjecture2_le_two_mul` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Target1` | `conjecture2_m3_le_40` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Target1` | `conjecture2_m4_le_40` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Quadratic` | `gauss_eureka_canonical` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Quadratic` | `eureka_step_overlap` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Quadratic` | `conjecture4_le_three_mul_add_three` | `[propext, Quot.sound]` |
| `OeisA160324_Quadratic` | `conjecture4_quadratic` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Quadratic` | `conjecture2_quadratic` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `canonical_covers_of_six_perm` | `[propext, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `tri_split_mod3` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `gauss_eureka_nonskew` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | **`conjecture4_beyond_quadratic`** (`n ≤ m * (m + 2)`) | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `eureka_step_overlap_tight` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture4_tight_interval` (`r ≤ m - 4`) | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture2_cubic_exact` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | **`conjecture2_cubic`** (`∀ m ≥ 12, n ≤ m ^ 3 / 4`) | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture4_infinite_bands` | `[propext, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture2_infinite_bands` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture4_unbounded` | `[propext, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture2_unbounded` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture4_m3_nine_mul_sq_add_one` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture4_m3_three_mul_sq_sub` | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_SuperQuadratic` | `conjecture4_m3_diagonal` | `[propext, Quot.sound]` |

---

## 3. Exact Python Verification (`pytest`)

- [scripts/verify_witnesses.py](scripts/verify_witnesses.py) → **`4 passed in 0.13s`**
  - `bounded_witnesses_smoke.json` (484 exact witnesses)
  - `window_coverage_summary.json` schema
  - `colab_superquadratic_recon.json` schema & exact witness checks (`7,140` triples / `0` violations)

---

## 4. Google Colab Verification Runs

1. **Deep Sieve (`certificates/colab_deep_verification.json`, 4.16 s):** **27,000,017** `(m, n)` pairs across `m ∈ [3..100]`, **0 counterexamples** (`Raw0 = 258,854` at `m = 100` closed by `r ∈ [0, 97]`).
2. **Ordered Coverage (`certificates/window_coverage_summary_colab.json`, 1.63 s):** `N_tri(m) = 2m + 1` for every tested `m ∈ [3..50]`.
3. **Phase 3 Reconnaissance (`certificates/colab_superquadratic_recon.json`, 1.693 s):**
   - Exact 6-permutation criterion verified across **`7,140`** canonical triples with **`0`** violations.
   - Multi-layer union fully covered for all 17 tested `m ∈ [4..120]`.
   - Isolated gap diagnostics: `(m=4, Q=33)` missed values (e.g., `134, 137..140`) are covered by neighboring-`Q` witnesses such as `[4,134,3,6,5,1]` and `[4,138,0,8,3,0]`; `(m=6, Q=8)` unique rep `[4,2,2]` misses `{55, 60}`, covered by `[6,55,0,2,4,1]` (`Q=7`) and `[6,60,3,4,0,2]` (`Q=9`).

---

## 5. Practical Note
- If cloning inside a cloud-synced folder, exclude `formal-conjectures/.lake` from sync to avoid slow file interception during `lake` builds.
