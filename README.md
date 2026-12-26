# OEIS A160324 Conjecture 4 & Conjecture 2 — Lean 4 Formalization (`v2.0`)

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)

Formal Lean 4 proofs and Google Colab verification certificates for **OEIS A160324 Conjecture 4** (Zhi-Wei Sun, 2009) and its corollary **Conjecture 2**, matching the upstream statement in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/160324.lean`):

```lean
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

theorem conjecture4 (m : ℕ) (hm : 2 < m) (n : ℕ) :
    ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 ∧
      n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r
```

## Documentation & White Paper (`v2.0`)

- **Bilingual White Paper (English + 简体中文, arXiv / ITP / CPP style):**
  - PDF: [`docs/WHITEPAPER_A160324_BILINGUAL.pdf`](docs/WHITEPAPER_A160324_BILINGUAL.pdf)
  - Markdown: [`docs/WHITEPAPER_A160324_BILINGUAL.md`](docs/WHITEPAPER_A160324_BILINGUAL.md)
  - XeLaTeX source: [`docs/WHITEPAPER_A160324_BILINGUAL.tex`](docs/WHITEPAPER_A160324_BILINGUAL.tex)
- **Verification Walkthrough:** [`WALKTHROUGH.md`](WALKTHROUGH.md)

## Headline Verified Results (`34` Audited Theorems, `3,105` Lines of Lean 4)

All 4 proof modules compile with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets) only:

1. **Gauss's Eureka Theorem (`proofs/GaussEureka.lean`, 1,006 lines):** From-scratch Ankeny (1957) geometry-of-numbers proof (not in Mathlib4 `v4.36.0` or `v4.38.0-rc2`).
2. **Quadratic Regime (`proofs/OeisA160324_Target1.lean`, 351 lines; `proofs/OeisA160324_Quadratic.lean`, 637 lines):** `∀ m > 2, ∀ n ≤ m * (m + 1)` for both `conjecture4` and `conjecture2`.
3. **Phase 3 (`v2.0`) Breakthroughs (`proofs/OeisA160324_SuperQuadratic.lean`, 1,111 lines — Phase 1–2 files 100% untouched):**
   - Exact **6-permutation covering theorem** (`canonical_covers_of_six_perm`), doubling allowable spread to `2 * (m - 2)`.
   - Exact **mod-3 triangular splitting** (`tri_split_mod3`, `gauss_eureka_nonskew`) & **`conjecture4_beyond_quadratic`**: `∀ m > 2, ∀ n ≤ m * (m + 2), Conjecture4At m n`.
   - Tightened overlap (`eureka_step_overlap_tight`) giving `r ≤ m - 4` on `[2m + 3, m * (m - 1)]` (`m ≥ 5`).
   - Unconditional **cubic `Ω(m³)` theorem for `conjecture2`**: `conjecture2_cubic_exact` (`∀ m > 2`) and **`conjecture2_cubic`**: `∀ m ≥ 12, ∀ n ≤ m ^ 3 / 4, Conjecture2At m n`.
   - Explicit **unbounded (`n → ∞`) infinite families** for both conjectures plus three exact zero-remainder `m = 3` quadratic families (`9k^2 + 1`, `3k^2 - k`, `9 * tri k + 3k`).

> **Open-Problem Status:** Unrestricted `conjecture4` (`n > m * (m + 2)`), unrestricted `conjecture2` (`n > m^3 / 4`), and `m = 3` for large squarefree `6n + 1` remain open research problems in mathematics.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `docs/WHITEPAPER_A160324_BILINGUAL.*` | Bilingual `v2.0` (EN / 简体中文) white paper in Markdown, XeLaTeX, and compiled PDF. |
| `WALKTHROUGH.md` | Sanitized repository walkthrough covering Phases 1–3, 34-theorem axiom audit, and Colab runs. |
| `proofs/GaussEureka.lean` | From-scratch Ankeny (1957) proof of `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka`. |
| `proofs/OeisA160324_Target1.lean` | Polygonal decompositions, covering lemmas, sharp `n ≤ 2 * m` bound, base cases (`m = 3, 4`), and `conjecture2At_of_conjecture4At`. |
| `proofs/OeisA160324_Quadratic.lean` | Canonical Eureka ordering, 4-perm stitching, unbounded `Q → Q + 1` overlap, and quadratic regime theorems. |
| `proofs/OeisA160324_SuperQuadratic.lean` | Phase 3: 6-perm covering, `tri_split_mod3`, `conjecture4_beyond_quadratic`, `conjecture2_cubic`, and unbounded families. |
| `scripts/verify_lean.ps1` | Strict PowerShell verifier across all 4 Lean modules (`-DwarningAsError=true`, `#print axioms`). |
| `scripts/check_axioms.lean` | `#print axioms` audit across all 34 theorems. |
| `scripts/verify_witnesses.py` | Exact Python `int` witness verifier and `pytest` schema suite (`4 passed`). |
| `colab_jobs/sieve_window_coverage.py` | Numba / PyTorch / NumPy sieve for ordered triangular coverage and full checks. |
| `colab_jobs/sieve_superquadratic.py` | Phase 3 reconnaissance script (6-perm criterion, mod-3 split, multi-`Q` union, gap diagnostics). |
| `certificates/` | Verified smoke witnesses, Colab 27M deep sieve, ordered coverage, and Phase 3 recon JSON summaries. |
| `GEMINI.md` | Project conventions and verification guardrails. |

## Reproduction

### Lean 4 Proof Suite (Windows PowerShell)

```powershell
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout 685248b9d6c7d694d8f07fa39723ebd7d4c32768
Set-Location formal-conjectures
lake exe cache get
Set-Location ..
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1
```

### Exact Python Witness & Certificate Suite

```powershell
pytest -v scripts/verify_witnesses.py
```
