# Project Rules: OEIS A160324 Conjecture 4 (Target 1)

1. **No Unbounded Local Loops**: Any Python/C++ search exceeding 10 seconds or 10^6 iterations MUST be dispatched to Google Colab via `colab-mcp`.
2. **Compact Certificate Pattern**: Never dump megabytes of raw arrays into chat or MCP context. Export compact JSON witness tables on Colab into `certificates/` and pull them cleanly.
3. **Exact Arithmetic Only**: Floating-point or GPU heuristic outputs are untrusted. Every witness `(m, n, x1, x2, x3, r)` must be re-verified locally in exact Python `int` arithmetic via `scripts/verify_witnesses.py` (`pytest`) before generating Lean 4 certificates.
4. **Zero-Sorry & Clean Axioms Policy**: Never claim a lemma or target is solved until `scripts/verify_lean.ps1` passes with zero `sorry`, no `native_decide`, `-DwarningAsError=true` on our proof files, and `#print axioms` restricted to `[propext, Classical.choice, Quot.sound]` (or fewer).
5. **Mathlib4 Honesty Check**: Do NOT assume Gauss's Eureka theorem or Legendre's three-square theorem exists in Mathlib4 (only `SumTwoSquares.lean` and `SumFourSquares.lean` exist in Mathlib4 `v4.38.0-rc2`).
6. **Upstream Repo Safety**: Never run bare `lake build --wfail` on all of `formal-conjectures` (it contains open conjectures with `sorry`); build only `FormalConjectures.OEIS.«160324»` and check our own `proofs/` files strictly.

## Research Frontier Context (Patch v1.1)

- **Key Implication (`conjecture4 → conjecture2`)**: Splitting `r ≤ m - 3` into `r` copies of `polygonalNumber _ 1 = 1` and `(m - 3 - r)` copies of `polygonalNumber _ 0 = 0` turns any solution to `conjecture4` at `(m, n)` into a solution to `conjecture2` at `(m, n)`.
- **Path A (Ordered Triangular Coverage `N_tri(m)`)**: Benchmark `x1 ≥ x2 ≥ x3` (so `T1 ≥ T2 ≥ T3`, zero shift coefficient on the largest triangular term `T1`) in `colab_jobs/sieve_window_coverage.py` and track the first gap `N_tri(m)` and ratio `N_tri(m) / m^2` in `certificates/window_coverage_summary.json`.
- **Path B (Large `n` & `m = 3` Frontier)**: The `m = 3` (`r = 0`) case is open for large squarefree `6n + 1`; for `m ≥ 4`, the remainder window `r ∈ [0, m - 3]` provides flexibility to avoid local quadratic-form obstructions.
- **Note on Patch v1.1 Tooling**: Keep root `GEMINI.md` and global `colab-mcp` (`C:\Users\jeffy\.gemini\config\mcp_config.json`) on Windows instead of `.agent/GEMINI.md`, `.agents/mcp_config.json`, or Linux-only `google-colab-cli`.
