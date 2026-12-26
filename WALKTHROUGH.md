# Walkthrough: OEIS A160324 Conjecture 4 & Conjecture 2 (Target 1)

This walkthrough summarizes the completed Lean 4 formalizations, strict verification suite, exact Python witness checks, and live Google Colab sieve runs for **`OeisA160324.conjecture4`** (and its corollary `conjecture2`).

For the full bilingual (English / 简体中文) formal-mathematics paper, see:
- [docs/WHITEPAPER_A160324_BILINGUAL.md](docs/WHITEPAPER_A160324_BILINGUAL.md)
- [docs/WHITEPAPER_A160324_BILINGUAL.tex](docs/WHITEPAPER_A160324_BILINGUAL.tex)
- [docs/WHITEPAPER_A160324_BILINGUAL.pdf](docs/WHITEPAPER_A160324_BILINGUAL.pdf)

> **Exact Scope & Honesty Statement**
> - **Formally proved (zero `sorry`, zero `native_decide`, standard Lean axioms only):**
>   1. **Gauss's Eureka Theorem** from scratch in Lean 4 (Ankeny 1957 geometry-of-numbers proof; **not** in Mathlib4 `v4.36.0` or `v4.38.0-rc2`).
>   2. The **complete quadratic regime** `∀ m > 2, ∀ n ≤ m * (m + 1)` for both **`OeisA160324.conjecture4`** and **`OeisA160324.conjecture2`**.
> - **Still open in mathematics:** The unrestricted conjecture (`∀ m > 2, ∀ n : ℕ`, i.e., `n > m * (m + 1)` — including `m = 3` for large squarefree `6n + 1`) remains an open research problem.

---

## 1. Repository Layout & Upstream Target

- **Project guardrails:** [GEMINI.md](GEMINI.md)
- **Upstream target:** `FormalConjectures.OEIS.«160324»` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (tested at commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, pinned to `leanprover/lean4:v4.36.0`, 9,117/9,117 Mathlib4 cache files)
  ```lean
  def polygonalNumber (k x : ℕ) : ℕ :=
    (k - 2) * (x * (x - 1) / 2) + x

  theorem conjecture4 (m : ℕ) (hm : 2 < m) (n : ℕ) :
      ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 ∧
        n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r
  ```

---

## 2. Lean 4 Formalizations & `#print axioms` Audit

All three modules are compiled and audited by [scripts/verify_lean.ps1](scripts/verify_lean.ps1) with [scripts/check_axioms.lean](scripts/check_axioms.lean):
- [proofs/GaussEureka.lean](proofs/GaussEureka.lean) (1,006 lines) — from-scratch Ankeny (1957) proof of `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka`.
- [proofs/OeisA160324_Target1.lean](proofs/OeisA160324_Target1.lean) (351 lines) — algebraic decompositions, covering lemmas, sharp `n ≤ 2 * m` bound, kernel-decided base cases (`m = 3, 4`, `n ≤ 40`), and `conjecture4 → conjecture2` implication.
- [proofs/OeisA160324_Quadratic.lean](proofs/OeisA160324_Quadratic.lean) (637 lines) — canonical Eureka ordering, permutation + `0 ↔ 1` flip window stitching, polynomial `Q → Q + 1` overlap inequality (`eureka_step_overlap`), `[0, 3m + 3]` bridge, and headline theorems `conjecture4_quadratic` and `conjecture2_quadratic`.

### Complete `#print axioms` Audit (19 Theorems)

| Module | Theorem / Lemma | Axioms Used |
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
| `OeisA160324_Quadratic` | **`conjecture4_quadratic`** (`∀ m > 2, ∀ n ≤ m * (m + 1)`) | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Quadratic` | **`conjecture2_quadratic`** (`∀ m > 2, ∀ n ≤ m * (m + 1)`) | `[propext, Classical.choice, Quot.sound]` |

### Strict Verification Output (`scripts/verify_lean.ps1`)
- `[1/4]` Comment-stripped forbidden token scan (`sorry`, `admit`, `native_decide`, `decide +native`, `axiom`): **OK: none found across all 3 modules.**
- `[2/4]` `lake build FormalConjectures.OEIS.«160324»`: **Build completed successfully (18863 jobs).**
- `[3/4]` Compile all 3 modules with `-DwarningAsError=true` to `proofs/.olean/*.olean`: **OK: all 3 modules compiled with zero errors and zero warnings.**
- `[4/4]` `#print axioms` audit via `check_axioms.lean`: **OK: axioms audit passed (only standard axioms or none).**
- Final result: **`ALL LEAN CHECKS PASSED.`**

---

## 3. Exact Local Witness Verification (`pytest`)

- Sieve script: [colab_jobs/sieve_window_coverage.py](colab_jobs/sieve_window_coverage.py)
- Exact Python `int` verifier: [scripts/verify_witnesses.py](scripts/verify_witnesses.py)
- Smoke certificates: [certificates/bounded_witnesses_smoke.json](certificates/bounded_witnesses_smoke.json) (484 witnesses), [certificates/window_coverage_summary.json](certificates/window_coverage_summary.json)
- Command: `pytest -v scripts/verify_witnesses.py` -> **`3 passed in 0.12s`**

---

## 4. Live Google Colab Verification

Runtime: Python `3.13.18`, Linux x86_64, 2 CPUs, Numba `0.64.0`, PyTorch `2.14.1+cpu`.

### A. Deep Verification Run — 27,000,017 `(m, n)` Pairs Checked, 0 Counterexamples
Saved in [certificates/colab_deep_verification.json](certificates/colab_deep_verification.json) (4.16s total):

| `m` | Check Limit `n` | Counterexample | Min Ways (`n ≥ 0`) | Min Ways (`n ≥ 100`) | `arg min` (`n ≥ 100`) | `Raw0` (`r = 0` gaps) | Time (s) |
| ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 2,000,000 | NONE | 1 | 2 | 111 | 0 | 0.890 |
| 4 | 2,000,000 | NONE | 1 | 2 | 129 | 7 | 0.615 |
| 5 | 2,000,000 | NONE | 1 | 2 | 145 | 18 | 0.481 |
| 6 | 2,000,000 | NONE | 1 | 4 | 126 | 33 | 0.422 |
| 7 | 2,000,000 | NONE | 1 | 5 | 104 | 75 | 0.355 |
| 8 | 2,000,000 | NONE | 1 | 4 | 278 | 119 | 0.285 |
| 9 | 2,000,000 | NONE | 1 | 4 | 104 | 179 | 0.264 |
| 10 | 2,000,000 | NONE | 1 | 5 | 125 | 253 | 0.254 |
| 12 | 2,000,000 | NONE | 1 | 2 | 107 | 594 | 0.215 |
| 15 | 2,000,000 | NONE | 1 | 2 | 131 | 1,049 | 0.183 |
| 20 | 1,000,000 | NONE | 1 | 2 | 106 | 2,719 | 0.049 |
| 25 | 1,000,000 | NONE | 1 | 2 | 131 | 5,823 | 0.042 |
| 30 | 1,000,000 | NONE | 1 | 2 | 156 | 10,412 | 0.035 |
| 40 | 1,000,000 | NONE | 1 | 2 | 206 | 25,866 | 0.026 |
| 50 | 1,000,000 | NONE | 1 | 1 | 102 | 48,065 | 0.021 |
| 75 | 1,000,000 | NONE | 1 | 1 | 152 | 145,900 | 0.014 |
| 100 | 1,000,000 | NONE | 1 | 1 | 100 | 258,854 | 0.011 |

### B. Patch v1.1 Ordered Triangular Coverage Run
Saved in [certificates/window_coverage_summary_colab.json](certificates/window_coverage_summary_colab.json) (1.63s total):
- For every tested `m ∈ {3, 4, 5, 6, 7, 8, 10, 12, 15, 20, 30, 50}`, strict ordering `x1 ≥ x2 ≥ x3` hits `N_tri(m) = 2m + 1`, matching our sharp Lean theorem `conjecture4_le_two_mul`.
- Allowing permutations + `0 ↔ 1` flips closes all intermediate gaps in the quadratic regime (`n ≤ m * (m + 1)`), formally proved in `proofs/OeisA160324_Quadratic.lean`.
- At `m = 100`, all **258,854** gaps present without remainders (`r = 0`) are eliminated completely by `r ∈ [0, 97]`.

---

## 5. Practical Note
- If cloning inside a cloud-synced folder, exclude `formal-conjectures/.lake` from sync to avoid slow file interception during `lake` builds.
