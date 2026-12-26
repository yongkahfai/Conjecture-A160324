# OEIS A160324 Conjecture 4 & Conjecture 2 — Lean 4 Quadratic-Regime Proofs

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)

Formal Lean 4 proofs and computational verification certificates for **OEIS A160324 Conjecture 4** (Zhi-Wei Sun, 2009) and its corollary **Conjecture 2**, matching the upstream statement in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/160324.lean`):

```lean
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

theorem conjecture4 (m : ℕ) (hm : 2 < m) (n : ℕ) :
    ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r
```

## Documentation & White Paper

- **Bilingual White Paper (English + 简体中文, arXiv / ITP / CPP style):**
  - PDF: [`docs/WHITEPAPER_A160324_BILINGUAL.pdf`](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
  - Markdown: [`docs/WHITEPAPER_A160324_BILINGUAL.md`](docs/WHITEPAPER_A160324_BILINGUAL.md)
  - XeLaTeX source: [`docs/WHITEPAPER_A160324_BILINGUAL.tex`](docs/WHITEPAPER_A160324_BILINGUAL.tex)
- **Verification Walkthrough:** [`WALKTHROUGH.md`](WALKTHROUGH.md)

## Scope & Status

- **Formally proved in Lean 4** (compiled with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. **Gauss's Eureka Theorem** proved from scratch via Ankeny's (1957) geometry-of-numbers proof (`proofs/GaussEureka.lean`) — not present in Mathlib4 `v4.36.0` or `v4.38.0-rc2`.
  2. The **complete quadratic regime** `∀ m > 2, ∀ n ≤ m * (m + 1)` for both **`OeisA160324.conjecture4`** and **`OeisA160324.conjecture2`** (`proofs/OeisA160324_Quadratic.lean`, building on `proofs/OeisA160324_Target1.lean`).
- **Still open in mathematics:** The unrestricted conjecture (`∀ m > 2, ∀ n : ℕ`, i.e. `n > m * (m + 1)`, including `m = 3` for large squarefree `6n + 1`) remains an open research problem.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `docs/WHITEPAPER_A160324_BILINGUAL.*` | Bilingual (EN / 简体中文) white paper in Markdown, XeLaTeX, and compiled PDF formats. |
| `WALKTHROUGH.md` | Sanitized repository walkthrough covering proofs, axiom audit, and Colab runs. |
| `proofs/GaussEureka.lean` | From-scratch Ankeny (1957) proof of `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka`. |
| `proofs/OeisA160324_Target1.lean` | Polygonal decompositions, covering lemmas, sharp `n ≤ 2 * m` bound, kernel-checked base cases (`m = 3, 4`, `n ≤ 40`), and `conjecture2At_of_conjecture4At`. |
| `proofs/OeisA160324_Quadratic.lean` | Canonical Eureka ordering, window stitching, polynomial `Q → Q + 1` overlap inequality (`eureka_step_overlap`), `[0, 3m + 3]` bridge, and headline theorems `conjecture4_quadratic` and `conjecture2_quadratic`. |
| `scripts/verify_lean.ps1` | Strict PowerShell verifier: comment-stripped forbidden-token scan, upstream build, `-DwarningAsError=true` compilation, and `#print axioms` audit. |
| `scripts/check_axioms.lean` | `#print axioms` audit across all 19 theorems in the three Lean modules. |
| `scripts/verify_witnesses.py` | Exact arbitrary-precision Python `int` witness verifier and `pytest` suite. |
| `colab_jobs/sieve_window_coverage.py` | Numba / PyTorch / NumPy sieve for ordered triangular coverage and full conjecture checks. |
| `certificates/` | Local smoke witnesses and Google Colab verification JSON summaries. |
| `GEMINI.md` | Project conventions and verification guardrails. |

## Verified Results

### Lean 4 Proof Suite (`scripts/verify_lean.ps1` + `scripts/check_axioms.lean`)

All **19 audited theorems** pass with zero errors, zero warnings (`-DwarningAsError=true`), zero forbidden tokens, and only standard Lean axioms:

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
| `OeisA160324_Quadratic` | **`conjecture4_quadratic`** (`∀ m > 2, ∀ n ≤ m * (m + 1)`) | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Quadratic` | **`conjecture2_quadratic`** (`∀ m > 2, ∀ n ≤ m * (m + 1)`) | `[propext, Classical.choice, Quot.sound]` |

### Computational Verification

- **Exact local witness check (`pytest -v scripts/verify_witnesses.py`):** `3 passed` (484 exact witnesses in `certificates/bounded_witnesses_smoke.json`).
- **Google Colab deep sieve (`certificates/colab_deep_verification.json`):** **27,000,017** `(m, n)` pairs checked across `m ∈ [3..100]` (up to `n = 2,000,000` for `m ≤ 15` and `n = 1,000,000` for `m ≥ 20`), **0 counterexamples**. At `m = 100`, all `258,854` gaps with `r = 0` are completely eliminated by `r ∈ [0, 97]`.
- **Google Colab ordered coverage (`certificates/window_coverage_summary_colab.json`):** For every tested `m ∈ {3, 4, 5, 6, 7, 8, 10, 12, 15, 20, 30, 50}`, strict ordering `x1 ≥ x2 ≥ x3` gives `N_tri(m) = 2m + 1`, matching `conjecture4_le_two_mul`.

## Reproduction

### Lean 4 Proof Suite (Windows PowerShell)

1. Install Lean 4 via `elan`.
2. Clone `google-deepmind/formal-conjectures` into `formal-conjectures/` (tested at commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean toolchain `leanprover/lean4:v4.36.0`) and download the Mathlib cache:
   ```powershell
   git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
   git -C formal-conjectures checkout 685248b9d6c7d694d8f07fa39723ebd7d4c32768
   Set-Location formal-conjectures
   lake exe cache get
   Set-Location ..
   ```
3. Run the strict verification suite:
   ```powershell
   powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1
   ```

### Exact Python Witness Verification

```powershell
pytest -v scripts/verify_witnesses.py
```
