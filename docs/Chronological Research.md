# Chronological Research Log: OEIS A160324 in Lean 4

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`, ORCID: `0009-0004-6461-3938`)  
**Repository:** <https://github.com/yongkahfai/Conjecture-A160324>  
**Zenodo Concept DOI:** <https://doi.org/10.5281/zenodo.25709353>  
**Upstream Target:** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, Lean `v4.36.0`, Mathlib `v4.36.0`)  
**Last Updated:** `2027-01-01` (through **Phase 11 / `v10.1`**, branch `main`)

> **Purpose:** This living document records the complete end-to-end research and formalization journey from Day 0 through the current state—tracking architecture choices, computational reconnaissance, dead ends and bugs hit, mathematical discoveries, Palomar Registry intake troubleshooting, and every kernel-verified theorem.
>
> **Provenance & AI Disclosure:** Phases 1–8 were **reconstructed retrospectively** from git history and artifacts when this chronicle was first committed after Phase 8, and maintained incrementally from Phase 8A onward. This formalization was developed with assistance from **Gemini** and **Google Antigravity** (used for numerical reconnaissance, proof drafting, and refactoring), under human architecture, mathematical review, and strict mechanical verification in Lean `4.36.0`. **Claude Code** assisted later with text and metadata corrections, a CI preflight workflow, and a dependency trace; it did not write or change any proof in `proofs/`.
>
> **Verification Standard:** Every proof module under `proofs/*.lean` begins with `module`, compiles with `-DwarningAsError=true` under default `maxHeartbeats` (`200000`), and contains **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero `decide +native`**, **zero custom `axiom`**, **zero `set_option`**, and **zero `termination_by`** (in Phase 7+/8/9/10/11 modules and all `Challenge.lean`-bound helpers). Every headline theorem is audited via `#print axioms` and depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
>
> **Honesty & Scope Note:** This repository provides an **independent Lean 4 formal proof** of **Conjecture 2 for all `m ≥ 4` and all `n : ℕ`**, together with the formal equivalence **`conjecture2 ↔ conjecture1`** (standard axioms only; the proofs depend on real and complex analysis through Mathlib's Dirichlet and Minkowski theorems, and only the 3D Hermite and genus-reduction lemmas of `DicksonRegular2510` and `RegularForm123` avoid real analysis), plus unconditional partial, asymptotic-density, and infinite-prime results, and from-scratch formalizations of classical theorems (Gauss's Eureka Theorem, Legendre's Three-Square Theorem, the Fermat–Cauchy Polygonal Number Theorem, and congruence-class representation theorems for `2X² + 5Y² + 10Z²` on `M % 8 = 7, M % 5 = 2` and `X² + 2Y² + 3Z²` on `24k + 11` and `3(2k + 1)`). Unrestricted **Conjecture 1** (all `n ∈ ℕ`), **Conjecture 2 at `m = 3`**, **Conjecture 3** (all `k ≥ 1`), and **Conjecture 4** (all `m > 2, n ≥ 0`) remain **open**. Unrestricted **Conjecture 5** (that for every `m > 2`, all sufficiently large `n` satisfy `Conjecture5At m n`) was **disproved in Lean 4 at `m = 33`** by `lefttosolve2/open-math-agents#15250` (Nov 28, 2026) and tracked upstream in `google-deepmind/formal-conjectures#10965` (approved Dec 23, 2026), while our formalized positive-density progressions for `m = 3, 4, 5` remain valid partial results. The earlier `v5.0.0` Palomar submission was withdrawn and `google-deepmind/formal-conjectures#12029` closed; this repository is archived as an independent GitHub/Zenodo formalization.

---

## Live Project Dashboard (`v10.1`, Branch `main`)

| Metric | Value |
| :--- | :--- |
| Proof modules (`proofs/*.lean`) | **`49`** (`34,436` exact LF lines) |
| Audited theorems (`scripts/check_axioms.lean`) | **`157`** (standard Lean axioms only) |
| Standalone Mathlib4 PR artifacts (`artifacts/*.lean`) | **`2`** (`3,822` lines combined) |
| JSON verification certificates (`certificates/*.json`) | **`18`** |
| Python reconnaissance & emitter scripts (`colab_jobs/*.py`) | **`15`** (`11,212` exact LF lines) |
| Exact certificate verifier (`pytest -v scripts/verify_witnesses.py`) | **`12 passed`** |
| Comparator declarations (`Challenge.lean` ↔ `Solution.lean`) | **`18`** (`checked = 40, mismatches = 0` on `phase11-v10`) |
| Branch state | `main` (`v10.1` released at `b41e050`, Linux CI green), `phase7-v6` (`eb67f29`, `v6.0`), `phase8-v7` (`a8442ea`, `v7.0`), `phase9-v8` (`05e5c35`, `v8.0`), `phase10-v9` (`78bb6f7`, `v9.0`), `phase11-v10` (`b41e050`, `v10.1`, merged into `main`) |

---

## Master Chronological Timeline

| Phase | Release | Date | Key Commit(s) | New Proof Modules (`proofs/*.lean`) | Total Modules | Total Proof Lines | Audited Theorems | Headline Advance |
| :--- | :---: | :---: | :--- | :--- | :---: | ---: | ---: | :--- |
| **0** | Setup | 2026-12-26 | `0741b56` | — | 0 | 0 | 0 | Lean `v4.36.0` + Mathlib4 + Google Colab MCP + zero-trust audit pipeline |
| **1** | `v1.0` | 2026-12-26 | `391dc02`, `a3d8ff9` | `GaussEureka` (`1,010`), `Target1` (`355`) | 2 | 1,365 | 14 | From-scratch Ankeny (1957) Eureka Theorem + `n ≤ 2m` linear regime |
| **2** | `v1.0` | 2026-12-26 | `ce73707`, `0049a81` | `Quadratic` (`641`) | 3 | 2,006 | 19 | Canonical Eureka step-overlap, `n ≤ m(m+1)` quadratic regime, bilingual monograph |
| **3** | `v2.0` | 2026-12-26 | `3dbcc6a`, `233e2e9` | `SuperQuadratic` (`1,115`) | 4 | 3,121 | 34 | 6-perm criterion, `n ≤ m(m+2)`, cubic Conjecture 2 (`⌊m³/4⌋`), unbounded bands |
| **4** | `v3.0`–`v3.1` | 2026-12-26 | `f8e2155`, `b36eefe` | `SquareDivisors` (`1,959`) | 5 | 5,080 | 52 | Even sphere `2M`, `m=3` pos. density `d=49,35` (`≈0.1216%`), `m≥d²+2`, degree-doubling tower |
| **P1** | `v3.1-palomar` | 2026-12-26 | `a726400`, `6d33126` | — | 5 | 5,080 | 52 | First Palomar packaging, full `module` migration, `original-proof` intake lessons |
| **5** | `v4.0` | 2026-12-27 | `cce5db8`–`b148b1a` | `LegendreThreeSquares` (`351`), `MultiLayer` (`1,657`) | 7 | 7,088 | 79 | Complete Legendre Three-Square Theorem + `SumThreeSquares_MathlibPR` + `0.34733%` union + CI |
| **6** | `v5.0` | 2026-12-27 | `9a6d5ef`–`2160563` | `CauchyPolygonal` (`683`), `EllipsoidAndC3` (`761`) | 9 | 8,532 | 103 | Complete Fermat–Cauchy Polygonal + `CauchyPolygonal_MathlibPR` + `C3`/`C5` + `m=4,5` geometry |
| **P2** | `v5.0-palomar` | 2026-12-27 | `c683aee`–`78a880c` | — | 9 | 8,532 | 103 | `source-based` YAML, canonical Apache-2.0 `LICENSE`, transitive comparator `mismatches=0` (`11` decls) |
| **7a** | `v6.0` | 2026-12-29 | `3549c8e` | `OnePercentDensity` (`2,390`) | 10 | 10,922 | 114 | `L13` zero-recursion Bonferroni `>1.01318%` + `conjecture3_le_100` (`max_n = 14,696`) |
| **7b** | `v6.0` | 2026-12-29 | `4af96dc` | `M5PositiveDensity` (`815`) | 11 | 11,737 | 117 | First `m > 3` unconditional `r=0` pos. density: `m=5, d=299` (`89401k + 61090`) |
| **7c** | `v6.0` | 2026-12-29 | `5a54f8a` | `DicksonRegular2510` (`1,111`), `M4PositiveDensity` (`646`) | 13 | 13,494 | 124 | From-scratch Dickson regularity (`2X²+5Y²+10Z²`) + `m=4, D=1309` (`m=3,4,5` complete!) |
| **7d** | `v6.0` | 2026-12-29 | `af829b5` | `Conjecture2M5Complete` (`1,422`) | 14 | 14,916 | 129 | Complete `∀ n : ℕ, Conjecture2At 5 n` (Hensel mod `89401`) + Pell/`m=7` spheres + Phase 8 probe |
| **P3** | `v6.0` | 2026-12-29 | `e281851`–`eb67f29` | — | 14 | 14,916 | 129 | Calibrated archival release, ORCID/Zenodo DOI, 16pp PDF, 14-decl Palomar bundle |
| **8** | `v7.0` | 2026-12-29 | `f12229c` | `SplitWalkCore` (`1,897`), `S1..S4` (`1,103`), `SplitWalk5713` (`1,093`) | **20** | **19,009** | **134** | Split-Prime Same-Sphere Walk on `{5,7,13}`: `36/455 ≈ 7.912%` + **infinitely many primes `6n+1`** |
| **8A–8C** | `v7.0` | 2026-12-30 | `phase8-v7` | — | 20 | 19,009 | 134 | 8A/8B recon diagnostics, 16-decl Palomar bundle, `v7.0` monograph PDF, Mathlib4 6-PR plan |
| **9A** | `v8.0-wip` | 2026-12-30 | `c793b7f` | `Conjecture2AllLargeM` (`1,406`) | 21 | 20,415 | 139 | Symmetric pairing + Nathanson: Conjecture 2 for all `m ≥ 8`, all `n : ℕ` |
| **9B** | `v8.0` | 2026-12-30 | `8c6964a` | `RegularForm123` (`1,203`), `Conjecture2M6M7Complete` (`1,780`) | **23** | **23,398** | **146** | Regular `X²+2Y²+3Z²` + `D=11,951` `4tri` cover: Conjecture 2 for **all `m ≥ 5`, all `n : ℕ`** |
| **9C** | `v8.0` | 2026-12-30 | `05e5c35` | — | 23 | 23,398 | 146 | Archival `v8.0` release, 15-decl Palomar bundle, bilingual monograph PDF, pushed `phase9-v8` |
| **10** | `v9.0` | 2026-12-30 | `8421b57` | `RegularForm123_ThreeMulOdd` (`332`), `Conjecture2M4Base_S1..S4` (`2,180`), `Conjecture2M4Complete` (`867`) | **29** | **26,777** | **152** | Conjecture 2 complete for **all `m ≥ 4`, all `n : ℕ`** + **`conjecture2 ↔ conjecture1`** |
| **10B** | `v9.0` | 2026-12-30 | `78bb6f7` | — | **29** | **26,777** | **152** | Archival `v9.0` release, 16-decl comparator bundle, bilingual monograph PDF, pushed `phase10-v9` |
| **11** | `v10.0` | 2026-12-30 | `83447b7`, `c5633ec` | `SplitWalk513Core`, `W4_S1..S13`, `WStar`, `K7/K29/K37/K41`, `513_7_29_37_41` | **49** | **34,436** | **157** | `{5,13}` + `{7,29,37,41}` mod-36 walk: `37,452/219,965 ≈ 17.0263%` of `ℕ`, `15/64` of `6n+1` |
| **11** | `v10.1` | 2026-12-31 | `phase11-v10` | — | **49** | **34,436** | **157** | Academic corrections, Conjecture 5 disproof status, prior-work citations, Concept DOI, CI `pipefail`, rebuilt PDF |

---

## Detailed Phase-by-Phase Chronicle

### Phase 0 — Environment, Tooling & Zero-Trust Protocol (2026-12-26)
- **Goal:** Establish a reproducible, zero-trust workflow combining high-throughput numerical reconnaissance on Google Colab (`colab-mcp`) with strict mechanical verification in Lean `4.36.0` against `google-deepmind/formal-conjectures` (`FormalConjectures.OEIS.«160324»`).
- **Setup:**
  - Installed Lean `v4.36.0` and Mathlib `v4.36.0` cache locally (linking root `.lake/packages` via junction to `formal-conjectures/.lake/packages` to avoid redundant downloads).
  - Connected Google Colab MCP for Numba/Python numerical sieving and XeLaTeX PDF builds (CJK support via `texlive-xecjk` + `fonts-noto-cjk`).
  - Established permanent engineering guardrails:
    - Comment-stripped forbidden-token scan (`sorry`, `admit`, `native_decide`, `decide +native`, `axiom`, and later `set_option` / `termination_by`).
    - `-DwarningAsError=true` on all proof modules.
    - `#print axioms` audit script (`scripts/check_axioms.lean`) verifying only `[propext, Classical.choice, Quot.sound]` or subsets.
    - Independent Python exact verifier (`scripts/verify_witnesses.py` under `pytest`).
    - Byte-for-byte immutability of already-verified prior `proofs/*.lean` modules on every new phase.
- **Problem Statement (Zhi-Wei Sun, 2009 — OEIS A160324):** For polygonal numbers $p_k(x) = \frac{(k-2)x^2 - (k-4)x}{2}$ and $a(n) = \#\{(x, y, z) \in \mathbb{N}^3 : x^2 + p_5(y) + p_6(z) = n\}$:
  - **Conjecture 1:** $a(n) > 0$ for all $n \in \mathbb{N}$ (including $n = 0$, matching `FormalConjectures/OEIS/160324.lean` verbatim).
  - **Conjecture 2:** For every $m \ge 3$ and $n \in \mathbb{N}$, $n = \sum_{i=0}^{m-1} p_{m+i+1}(x_i)$ has a solution in $\mathbb{N}^m$.
  - **Conjecture 3:** The sequence $a(n)$ hits every positive integer $k \ge 1$.
  - **Conjecture 4:** For every $m > 2$ and $n \in \mathbb{N}$, $n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r$ has a solution with $x_1, x_2, x_3, r \in \mathbb{N}$ and $r \le m - 3$ (`Conjecture4At m n`).
  - **Conjecture 5:** For every $m > 2$ and all sufficiently large $n \in \mathbb{N}$ ($\forall^{\infty} n$ in `Filter.atTop`), zero-remainder (`r = 0`) representation $n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3)$ (`Conjecture5At m n`). *(Subsequently disproved in Lean 4 at `m = 33` by `lefttosolve2/open-math-agents#15250`, Nov 28, 2026; upstream `google-deepmind/formal-conjectures#10965`, approved Dec 23, 2026.)*

---

### Phase 1 (`v1.0` Base) — Gauss's Eureka Theorem & Linear Regime (2026-12-26)
- **Commits:** `391dc02`, `0741b56`, `a3d8ff9`
- **Modules:** `proofs/GaussEureka.lean` (`1,010` lines), `proofs/OeisA160324_Target1.lean` (`355` lines) — **14 audited theorems**
- **Reconnaissance:**
  - `colab_jobs/sieve_window_coverage.py` → `certificates/colab_deep_verification.json` (`27,000,017` `(m, n)` pairs checked, `0` counterexamples, `4.16 s`) and `window_coverage_summary_colab.json` (confirming $N_{\text{tri}}(m) = 2m + 1$ in `1.63 s`).
- **Key Discovery / Mathlib Gap:** Mathlib `v4.36.0` did **not** contain Legendre's Three-Square Theorem or Gauss's Eureka Theorem ($N \equiv 3 \pmod 8 \implies N = a^2 + b^2 + c^2$). Rather than axiomatize it, we formalized **Ankeny's (1957) geometry-of-numbers proof** from scratch in `GaussEureka.lean`, exporting both `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka` (along with the unimodular ternary quadratic form representation lemma `unimodular_three_represents_sq`, which later became the engine for Phase 4 and Phase 5!).
- **Key Algebraic Foundation (`OeisA160324_Target1.lean`):**
  - `three_polygonal_decomp`, `completing_the_square_int`, `weighted_three_squares_int`.
  - Overlap covering lemmas: `overlap_covers_interval`, `overlap_covers_all_residues`.
  - Unconditional linear bounds: `conjecture4_le_two_mul`, `conjecture2_le_two_mul`, plus small-order closures `conjecture4_m3_le_40`, `conjecture4_m4_le_40`, `conjecture2_m3_le_40`, `conjecture2_m4_le_40`.

---

### Phase 2 (`v1.0` Complete) — Quadratic Regime & Bilingual Monograph (2026-12-26)
- **Commits:** `ce73707`, `0049a81`
- **Module:** `proofs/OeisA160324_Quadratic.lean` (`641` lines) — **5 new theorems (`19` total)**
- **Strategy & Result:** Combined `GaussEureka.gauss_eureka` with a canonical triangular-number step-overlap argument (`gauss_eureka_canonical`, `eureka_step_overlap`) to push both conjectures unconditionally across the entire quadratic interval:
  - `conjecture4_le_three_mul_add_three`
  - `conjecture4_quadratic` ($\forall m > 2, \forall n \le m(m+1), \text{Conjecture4At } m\, n$)
  - `conjecture2_quadratic`
- **Documentation:** Authored the first bilingual (English / 简体中文) white paper (`docs/WHITEPAPER_A160324_BILINGUAL.{md,tex,pdf}`), compiled via XeLaTeX on Colab, and updated author attribution to `Jeff Yong Kah Fai (杨家辉)`.

---

### Phase 3 (`v2.0`) — 6-Permutation Criterion, Cubic Bound & Unbounded Families (2026-12-26)
- **Commits:** `3dbcc6a`, `233e2e9`
- **Module:** `proofs/OeisA160324_SuperQuadratic.lean` (`1,115` lines) — **15 new theorems (`34` total)**
- **Reconnaissance:** `colab_jobs/sieve_superquadratic.py` → `certificates/colab_superquadratic_recon.json` (`m ∈ [4..120]`, `Q ≤ 3m²`, `7,140` canonical triples, `0` violations, `1.693 s`). Measured exact thresholds for `Q_single_4perm(m)`, `Q_single_6perm(m)`, balanced union gaps, and skew-layer obstructions (e.g., `m = 4, Q = 33` and `m = 6, Q = 8`).
- **Key Discoveries & Results:**
  - `canonical_covers_of_six_perm`: exact 6-permutation adjacent-spread criterion (`2 * min(d₁, d₂) ≤ m - 2` and `|d₁ - d₂| ≤ m - 2`), pushing spread up to `2(m - 2)`.
  - `tri_split_mod3` + `gauss_eureka_nonskew` → **`conjecture4_beyond_quadratic`**: $\forall m > 2, \forall n \le m(m+2), \text{Conjecture4At } m\, n$.
  - `eureka_step_overlap_tight` + `conjecture4_tight_interval` (`∀ m ≥ 5, n ∈ [2m+3, m(m-1)]` with strict trailing budget `r ≤ m - 4`).
  - **Cubic leap for Conjecture 2:** `conjecture2_cubic_exact` and **`conjecture2_cubic`** ($\forall m \ge 12, \forall n \le \lfloor m^3/4 \rfloor, \text{Conjecture2At } m\, n$).
  - **First unbounded ($n \to \infty$) families:** `conjecture4_infinite_bands`, `conjecture2_infinite_bands`, `conjecture4_unbounded`, `conjecture2_unbounded`, plus `m = 3` quadratic families (`9k² + 1`, `3k² - ...`, diagonal).

---

### Phase 4 (`v3.0` → `v3.1`) — Even-Sphere Parity, `m = 3` Positive Density & Degree-Doubling Tower (2026-12-26)
- **Commits:** `f8e2155` (`v3.0`), `b36eefe` (`v3.1`)
- **Module:** `proofs/OeisA160324_SquareDivisors.lean` (`1,959` lines) — **18 new theorems (`52` total)**
- **Reconnaissance:** `colab_jobs/sieve_phase4_sqdiv.py` → `certificates/colab_phase4_sqdiv_recon.json` (`9,667,737` sphere checks, `295,059` square-divisor triples, `0` failures, `41.198 s`).
- **Issue Hit — Parity Obstruction on `m = 3`:** The `m = 3` exact orthogonal sphere bijection is $s^2 + t^2 + u^2 = 2(6n + 1) = 12n + 2$. Because $2M \equiv 2$ or $6 \pmod 8$ for odd $M$, it is **even** and cannot plug directly into `GaussEureka.sum_three_squares_of_mod_eight_eq_three` ($8Q + 3$).
- **Resolution:** Built a brand-new Ankeny Gram construction directly atop `GaussEureka.unimodular_three_represents_sq`, handling base case $M = 1$ explicitly via $2 = 1^2 + 1^2 + 0^2$:
  - **`sum_three_squares_of_two_mul_odd`**: $\forall M \text{ odd}, \exists s, t, u \in \mathbb{Z}, s^2 + t^2 + u^2 = 2M$.
  - This completed **2 of the 3** congruence classes (odd $8k + 3$ and even $2M$ for odd $M$) of Legendre's Three-Square Theorem from scratch.
- **Key Results:**
  1. **Unconditional positive asymptotic density for `m = 3` (Conjectures 1, 2, 4):** Applying integer Euler/Hurwitz similarity rotations ($R^\top R = d^2 I_3$) with pure-kernel `decide` Weyl-chamber covers (zero lookup tables):
     - `d = 49` (`0`-split Weyl cover): `2401k + 400` (`conjecture4_m3_pos_density_49`, `conjecture2_m3_pos_density_49`, `conjecture1_pos_density_49`).
     - `d = 35` (`2`-way Weyl split): `1225k + 204` (`conjecture4_m3_pos_density_35`, `conjecture2_m3_pos_density_35`, `conjecture1_pos_density_35`).
     - Combined asymptotic density: **$\approx 0.1216\%$** of all $\mathbb{N}$!
  2. **Forced square divisors:** `exists_remainder_dvd_sq` for general $m \ge d^2 + 2$ using the `{0, 1}` slack budget $r \le m - 3$.
  3. **Polygonal buffer-squaring engine (`conjecture2`):** Activating $t$ sliding summands shrinks trailing slack to $r \le m - 3 - t$ via tightened cross-level overlap (`eureka_step_overlap_general`, `conjecture2_buffer_extend`), lifting coverage to:
     - **Quintic:** `conjecture2_quintic` ($\forall m \ge 40, n \le \lfloor m^5/32 \rfloor$).
     - **Arbitrary degree-doubling tower:** `conjecture2_degree_tower` ($n \le 32m(m/64)^{2^t}$), where $t$ may grow like $\sqrt{m}/16$, so the exponent $2^t$ is exponential in $\sqrt{m}$ (corrected 2027-01-01).
- **`v3.1` Calibration & Bug Fixes (`b36eefe`):**
  - Caught and fixed a Python timer variable-shadowing bug (`t0` shadowed by `(s0, t0, u0)`) in `sieve_phase4_sqdiv.py` → renamed to `t_start`.
  - Audited exact `wc -l` counts across all 5 `.lean` files (fixing an overstated earlier count in prose) and added formal `conjecture1` (`m = 3`) bridge corollaries (`conjecture1_of_conjecture4At_three`, `conjecture1_pos_density_49/35`).
  - Upgraded the bilingual monograph to a 10-page self-contained archival edition restoring Phases 1–3 alongside Phase 4.

---

### Palomar Registry Packaging & Intake Troubleshooting Log (2026-12-26 to 2026-12-27)
Between `v3.1` and `v6.0`, packaging the repository for the official Palomar Registry exposed **five concrete intake/comparator obstacles**—every one of which became a permanent project standard:

| # | Symptom / Rejection | Root Cause | Resolution |
| :---: | :--- | :--- | :--- |
| 1 | `sources original-proof entries must use relationship other` + 12h stall on `Preliminary metadata repair` | `formalization.yaml` mixed `type: "original-proof"` (`original` mode) with `relationship: "adapts"` on Ankeny 1957 (`source-based` mode) | Switched cleanly to `source-based` mode (`type: "paper"` + `adapts` for Ankeny/Nathanson; `type: "other"` + `background` for Sun's OEIS A160324; zero `original-proof` entries) |
| 2 | `must begin with the module header keyword` across all `.lean` files | Lean 4.36.0 Palomar pre-build gate enforces strict `module` system | Migrated all proof files, `Challenge.lean`, `Solution.lean`, `palomar_shim/`, and `scripts/check_axioms.lean` to `module` + `public import` + `@[expose] public section` (`a726400`→`6d33126`) |
| 3 | `repository licence file does not have one unambiguous standard SPDX match` | Slight corruption/deviation from verbatim canonical Apache-2.0 text | Replaced root `LICENSE` with exact verbatim canonical Apache-2.0 full text (`11,357` bytes, UTF-8 LF, `024d265`) |
| 4 | `lake comparator` rejected `024d265`: `Const does not match ... 'OeisA160324.exactUnionDensityQ._proof_2'` | Well-founded recursion (`termination_by L => L.length`) synthesized different `._proof_2` terms under `Challenge.lean`'s minimal imports vs `MultiLayer.lean`'s full imports | Removed `exactUnionDensityQ` & `conjecture1_union_density_gt_quarter_percent` from `Challenge.lean` (`78a880c`, keeping them proved in `MultiLayer.lean`), added permanent **zero-`termination_by` rule** for `Challenge`-bound helpers, and built a recursive transitive-constant comparator (`compare_transitive.lean`, confirming `mismatches=0`) |
| 5 | Divergent remote history after API syncs | Unrelated commit roots | Reconciled non-destructively via `git merge --allow-unrelated-histories -s ours` (`fc5e259`), preserving verified proof files untouched |

*(Private Palomar submission tracking URLs are kept strictly outside the repository and public documents.)*

---

### Phase 5 (`v4.0`) — Complete Legendre Three-Square Theorem & Multi-Layer Union (2026-12-27)
- **Commits:** `cce5db8`, `854ef0d`, `b148b1a`
- **Modules:** `proofs/LegendreThreeSquares.lean` (`351` lines), `proofs/OeisA160324_MultiLayer.lean` (`1,657` lines) — **27 new theorems (`79` total)**
- **Standalone Mathlib4 PR Artifact:** `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines, standalone `-DwarningAsError=true` verified)
- **Reconnaissance:** `colab_jobs/sieve_phase5_multilayer.py` → `certificates/colab_phase5_multilayer_recon.json` (`1,470` `R₃` triples, `10.184 s`). Scanned composite and prime moduli `{55,65,77,85,91,95,115,119}` and `{25,29,31,37,41,43,53}` for compact inclusion-exclusion covers.
- **Results:**
  1. **Complete Legendre Three-Square Theorem (`LegendreThreeSquares.lean`):**
     - Proved $N \equiv 1, 5 \pmod 8$ via the exact symmetric Ankeny matrix `[[N, 0, 1], [0, 2q, b], [1, b, c]]` with $q \equiv 1 \pmod 4$ (for $N \equiv 1$) or $q \equiv 3 \pmod 4$ (for $N \equiv 5$).
     - Added the necessity direction (`not_sum_three_squares_of_four_pow_mul_eight_add_seven`) and $4^a$ descent to prove the full `legendre_sum_three_squares_int_iff` and `legendre_sum_three_squares_iff` ($\exists a, b, c \in \mathbb{N}, a^2 + b^2 + c^2 = n \iff \neg \exists j, k, n = 4^j(8k+7)$).
  2. **Multi-Layer Bridging & Density Boost (`OeisA160324_MultiLayer.lean`):**
     - Formalized `skew_layer_bridged_by_neighbors`, bridging isolated skew $Q$-layers via non-skew $Q-1$ and $Q+1$ neighbors (`conjecture4_beyond_quadratic_v4`, `conjecture2_cubic_sharpened`, `conjecture2_degree_tower_sharpened`).
     - Added generic `Mod12Mat` rotation cover engines (`0`-split and `2`-split) and proved 4 new moduli (`d = 31, 43, 53, 55`), pushing the 6-modulus `conjecture1` union density to **`0.34733%`** (`conjecture1_union_density_gt_quarter_percent`).
  3. **CI Automation:** Added `.github/workflows/lean_ci.yml` automating forbidden-token checks, `lake build`, standalone Mathlib4 PR checks, `#print axioms`, and `pytest`.

---

### Phase 6 (`v5.0`) — Fermat–Cauchy Polygonal Number Theorem, `C3`/`C5` & `m = 4, 5` Geometry (2026-12-27)
- **Commits:** `9a6d5ef`, `bc76756`, `2824f6e`, `2160563`, `c683aee`, `024d265`, `78a880c`
- **Modules:** `proofs/CauchyPolygonal.lean` (`683` lines), `proofs/OeisA160324_EllipsoidAndC3.lean` (`761` lines) — **24 new theorems (`103` total)**
- **Standalone Mathlib4 PR Artifact:** `artifacts/CauchyPolygonal_MathlibPR.lean` (`2,258` lines, standalone `-DwarningAsError=true` verified)
- **Reconnaissance:** `colab_jobs/sieve_phase6_ellipsoid_cauchy.py` → `certificates/colab_phase6_recon.json` (`5.947 s`):
  - Verified the `291`-node universal Cauchy small-$n$ chain (`0` failures across `290,551` large-$n$ checks).
  - Verified the `m = 5` orthogonal sphere bijection (`0 / 1,550,036` failures).
  - Found exact `Conjecture 3` witnesses for `k ∈ [1..30]` (`max_n = 1,046`).
- **Results:**
  1. **Complete Fermat–Cauchy Polygonal Number Theorem (`CauchyPolygonal.lean`):** Formalized `cauchy_triangular`, `cauchy_square`, Nathanson's (1987) short proof (`nathanson_cauchy_lemma`, avoiding the `r = m - 1` remainder using two consecutive odd $B$ candidates for $n \ge 108(k-2)$), the compact `m`-independent `decide` reduction for small $n$, `cauchy_polygonal_strong`, and `cauchy_polygonal_number_theorem`.
  2. **Conjecture 3 & Conjecture 5 (`OeisA160324_EllipsoidAndC3.lean`):**
     - Verified `a_eq_aFast`, **`conjecture3_le_30`**, and unconditional unboundedness **`conjecture3_a_unbounded`** ($\forall M, \exists n, M \le a(n)$ via pigeonhole).
     - Formalized `Conjecture5At` (`r = 0`), `conjecture5_m3_of_dvd_union_phase5`, `conjecture5_infinite_diagonal`, and `conjecture5_unbounded`.
     - Built the denominator-free 3D Clifford/Cayley integer similarity engine (`cayley_ellipsoid_norm_eq`), proving `conjecture5_m4_nondiagonal_family` on `(5, 15, 3)`.
     - **Issue Discovered:** On the `(5, 15, 3)` ellipsoid for `m = 4`, a `CRT8 = 50%` obstruction blocked full finite-cover positive density (later completely eliminated in Phase 7c!).
     - Formalized the exact `m = 5` orthogonal sphere bijection (`S² + T² + U² = 60n + 41`), `m5_sphere_exists` (seeded by `LegendreThreeSquares`), and `conjecture5_m5_euler_lift`.
- **Palomar `v5.0` Bundle:** `main` at `78a880c80cec61578941e7c83d8083a267f709b6` (`11` flagship declarations, `source-based` `formalization.yaml`, canonical Apache-2.0 `LICENSE`, `compare_transitive.lean` `mismatches=0`).

---

### Phase 7 (`v6.0`, Subphases 7a–7d) — `> 1%` Density, Consecutive `m = 3, 4, 5` Positive Density & Complete `Conjecture 2` at `m = 5` (2026-12-29)

Because `main` (`78a880c`) was queued for Palomar `v5.0` review, all Phase 7 work proceeded on local branch **`phase7-v6`**.

#### Phase 7a — `> 1.013%` Density (`L13`) & `conjecture3_le_100` (`3549c8e`)
- **Module:** `proofs/OeisA160324_OnePercentDensity.lean` (`2,390` lines) — **11 new theorems (`114` total)**
- **Reconnaissance:** `colab_jobs/sieve_phase7_recon.py` → `certificates/colab_phase7_recon.json` (`10.89 s`).
- **Results:**
  - Added `4tri`, `8tri`, and `16tri` Weyl-chamber dispatchers and certified 7 new moduli: `23 (16tri)`, `25 (8tri)`, `29 (8tri)`, `37 (4tri)`, `41 (4tri)`, `47 (2split)`, `59 (4tri)` (`1,047` matrices, `0` failures over `k ≤ 10,000`).
  - Combined with the 6 prior moduli (`31, 35, 43, 49, 53, 55`) into `L13` (`conjecture1_of_dvd_union_one_percent`, `conjecture5_m3_of_dvd_union_one_percent`).
  - Proved a **zero-recursion** integer Bonferroni lower bound (`conjecture1_bonf2_gt_one_percent`): **$\approx 1.01318\% > 1/100$**, completely avoiding `termination_by`!
  - Extended `Conjecture 3` to **`conjecture3_le_100`** (`1 ≤ k ≤ 100`, `max_n = 14,696`) using the primitive `Nat.ble`/`Nat.beq` certified-root evaluator `checkAllCert` for `31 ≤ k ≤ 100` (building on `aFast` for `k ≤ 30`).

#### Phase 7b — First `m > 3` Unconditional `r = 0` Positive Density: `m = 5, d = 299` (`4af96dc`)
- **Module:** `proofs/OeisA160324_M5PositiveDensity.lean` (`815` lines) — **3 new theorems (`117` total)**
- **Reconnaissance:** `colab_jobs/probe_m5_phase7b.py` → `certificates/colab_phase7b_m5_probe.json` (`4.01 s`). Tested `d ∈ {119, 161, 187, 209, 221, 247, 253, 299}` on the `m = 5` sphere `S² + T² + U² = 60n + 41`.
- **Result:** `d = 299 = 13 × 23` achieved `100.0%` mod-60 coverage under `4tri` with `[97, 98, 97, 96]` = `388` matrices (`0` failures over `k ≤ 10,000`).
- **Results:** **`conjecture5_m5_pos_density_299`** (`89401k + 61090`, density `1/299²`), plus 3-line corollaries `conjecture4_m5_pos_density_299` and `conjecture2_m5_pos_density_299`. Also closed the CI `-DwarningAsError=true` asymmetry across all `proofs/*.lean` libraries.

#### Phase 7c — Regular Ellipsoid `2X² + 5Y² + 10Z²`, Dickson Regularity & `m = 4, D = 1309` (`5a54f8a`)
- **Modules:** `proofs/DicksonRegular2510.lean` (`1,111` lines), `proofs/OeisA160324_M4PositiveDensity.lean` (`646` lines) — **7 new theorems (`124` total)**
- **Reconnaissance:** `colab_jobs/probe_m4_regular2510.py` → `certificates/colab_phase7c_m4_probe.json` (`16.38 s`).
- **Discovery — Eliminating the `CRT8 = 50%` Obstruction:** Replacing `(5, 15, 3)` with the regular ternary form $2X^2 + 5Y^2 + 10Z^2 = 120(p_5(x_1) + p_6(x_2) + p_7(x_3)) + 47$ (via $X = 10x_2 + 5x_3 - 4, Y = 6x_1 - 1, Z = 2x_2 - 5x_3 + 1$) shrank the effective congruence space to just **`384 = 16 × 12 × 2` classes**, with both seeds $M_0 = 47$ and $M_0 = 23$ lying outside Dickson's exceptional set $E(2, 5, 10) = \{8k+3\} \cup \{25^s(5t \pm 1)\}$. Composing primitive `diag(2, 5, 10)` automorphs hit `100.0%` (`384/384`) at **`Δ = 1309 = 7 × 11 × 17`** with only **`140` matrices** (`[20, 17, 18, 18, 17, 16, 18, 16]`, `8tri`).
- **Results:**
  - **`DicksonRegular2510.lean`:** Minkowski-free from-scratch proof of `genus_2_5_10_represents_diag` (3D Hermite bound $m_1 \le 6$ + orthogonal splitting, without real analysis) and, using Mathlib's Dirichlet theorem, **`dickson_2_5_10_of_mod_40`** ($\forall M, M \equiv 7 \pmod 8 \land M \equiv 2 \pmod 5 \implies \exists X, Y, Z \in \mathbb{Z}, 2X^2 + 5Y^2 + 10Z^2 = M$).
  - **`OeisA160324_M4PositiveDensity.lean`:** `m4_regular_ellipsoid_int`, `m4_of_regular_cone`, and **`conjecture5_m4_pos_density_1309`** (`1713481k + 671113`, density `1/1309²`), plus `conjecture4_m4_pos_density_1309` and `conjecture2_m4_pos_density_1309`.
  - **Result:** Unconditional zero-remainder (`r = 0`) positive asymptotic density proved for **all three consecutive orders `m = 3, 4, 5`**.

#### Phase 7d — Complete Resolution of Conjecture 2 at `m = 5` (`∀ n : ℕ`) & Phase 8 Mystery Probe (`af829b5`)
- **Module:** `proofs/OeisA160324_Conjecture2M5Complete.lean` (`1,422` lines) — **5 new theorems (`129` total)**
- **Results:**
  1. **Smooth Hensel Surjectivity:** `poly9_add_poly10_surj_mod_89401` (`p_9(x_3) + p_{10}(x_4)` hits every residue mod `89401 = 13² × 23²` via explicit 1-step quadratic Hensel lift + CRT).
  2. **Complete `m = 5` Conjecture 2 Resolution:** Combined `poly9_add_poly10_surj_mod_89401` + `conjecture5_m5_pos_density_299` (tail `n ≥ N_5`) with a 2-stage polygonal buffer bootstrap (`[0..5]` 5-var, `[6..7643]` 4-var, `[7644..15000]` 3-var packed into 15 chunks) to prove **`conjecture2_m5_all_nat`** ($\forall n : \mathbb{N}, \text{Conjecture2At } 5\, n$) with **zero exceptions from `0` to `∞`**.
  3. **Higher-Order Geometry:** `pell_orthogonal_sphere_identity` (`m = 2w² + v²`), `m7_orthogonal_sphere_int`, `m7_sphere_exists`.
  4. **Phase 8 3-in-1 Mystery Probe (`colab_jobs/probe_phase8_mysteries.py` → `certificates/colab_phase8_mysteries.json`, `2.582 s`):**
     - Local obstruction scan for `conjecture5` across `m ∈ [3..120], q ∈ [2..120]`: **`0` obstructed `m` found** (note `m = 3` had `0` gaps `≤ 5000`; `m = 4` had `7` gaps, max `186`; `m = 5` had `17` gaps, max `2832`). **Caveat:** this scan checked single-modulus congruence obstructions only (correctly finding none at `m = 33`), whereas the Lean 4 disproof of Conjecture 5 at `m = 33` relies on an inert-prime odd-multiplicity obstruction on `v² + 2u²` norms.
     - Split-prime `R_p / p` walk test on `{5, 7, 11}`: single-prime `R_p / p` alone gave **`0%`** full `288`-state coverage in the 2-wall cone, motivating coupled walks in Phase 8! Note that `87.39%` of primes $6n+1 \le 48,000$ split at least one of `{5, 7, 11}`.
     - `Conjecture 4` boundary check (`m ∈ [12..160]`, `Q ≤ 9m/8`): `0` consecutive skew failures and `0` exact gaps (`m ∈ [12..80]`).

#### `v6.0` Archival Release & Palomar Polish (`e281851`, `faad711`, `eb67f29`)
- Added per-library `moreLeanArgs = ["-DwarningAsError=true"]` in `lakefile.toml` (`version = "6.0.0"`) and `-ChangedOnly` mode to `scripts/verify_lean.ps1`.
- Calibrated all docs to zero-hype academic phrasing, added ORCID (`0009-0004-6461-3938`), `.zenodo.json` (initial `v5.0.0` version DOI `10.5281/zenodo.25709354`; repository Concept DOI `10.5281/zenodo.25709353`), and `CITATION.cff`.
- Compiled the 16-page `v6.0` bilingual monograph PDF via two-pass XeLaTeX on Colab (`OVERFULL_COUNT=0`, `UNDEFINED_WARNINGS=0`).
- Trimmed `pell_orthogonal_sphere_identity` (unused `_hpell`) from `Challenge.lean`, finalizing the `14`-declaration `v6.0` Palomar bundle (`compare_transitive.lean` `mismatches=0`) on `phase7-v6` (`eb67f29`).

---

### Phase 8 (`v7.0`) — Breaking the Square-Divisor Barrier: Split-Prime Same-Sphere Walk on `{5, 7, 13}` (2026-12-29)
- **Branch & Commit:** `phase8-v7`, commit `f12229c9cf56809b3671515f9080e476bc0460d0` (`f12229c`; `main` and `phase7-v6` untouched)
- **Modules (`6` files, `4,093` lines — `20` total modules, `19,009` total lines, `134` audited theorems):**
  - `proofs/OeisA160324_SplitWalkCore.lean` (`1,897` lines)
  - `proofs/OeisA160324_SplitWalkW4_S1.lean`..`S4.lean` (`276, 276, 276, 275` lines = `1,103` lines)
  - `proofs/OeisA160324_SplitWalk5713.lean` (`1,093` lines)

#### Research Sequence (How We Got From `0%` to `100%`)
Every earlier `m = 3` positive-density theorem (`d = 49, 35, ..., 59`) required a **fixed square divisor** $d^2 \mid (6n + 1)$, so it could **never** cover primes $6n + 1$. Phase 8 removed that restriction using a **Split-Prime Same-Sphere Walk**:

1. **Dead End #1 — Single-prime `R_p / p`:** `0/15`, `0/28`, `0/66` states reached `288/288` mod-12 coverage in the 2-wall cone.
2. **Coupled `{5, 7}` + Left `R_3 / 3` (`6/35 = 17.14%` density):** Composing `R ∈ {I, A/5, B/7, BA/35}` (`9` sphere points × `48` `O_3(ℤ)` symmetries) plus `R_3 / 3` jumped coverage to **`391/420`** (`4tri`), `395/420` (`8tri`), and **`399/420`** (`16tri`, worst failing state missed only `6 / 7,776` mod-36 lifts!).
3. **Black-Box Avalanche & Exact Tangent-Line Theorem:**
   - Rather than dropping down to `mod 25`/`49`/`108`, we proved a 4-line algebraic theorem (**`tangent_line_sound`**): for $A^\top A = p^2 I_3$ with $A \sigma \equiv 0 \pmod p$ ($\sigma \cdot \sigma \not\equiv 0$), $[A v_0 / p \bmod p]$ is constrained to an exact **`p`-element tangent line** $T_p(A, \sigma) \subset \Sigma_p$ (`5` of `15` for $p=5$; `7` of `28` for $p=7$; `13` of `91` for $p=13$).
   - Running decoupled avalanche closure with $T_5, T_7, R_3$ pushed `W_4` from `391/420` → **`409/420`** (`410/420` at `8tri`/`16tri`) in `7` hops!
4. **Key Discovery — The Small-Sphere Phantom Obstruction (`n = 26`):**
   - A complete census of all `n ≤ 50,000` lacking an interior 2-wall solution ($y \ge 1, z \ge 1$) found **only `7` phantom values**: `n ∈ {1, 4, 5, 9, 26, 35, 74}`!
   - `n = 26` ($M = 157$, $2M = 314$) yields `7` Weyl-chamber points that sit squarely inside the `10` stubborn states of `{5, 7}` (and the `7` stubborn triples of `{5, 7, 11}`)—that single small sphere was blocking the entire local mod-36 closure!
   - **Bonus discovery:** Smallest phantom-free **2-prime** pair is **`{13, 17}`** (`48/221 = 21.719%`, `25%` of all primes $6n+1$!), a prime target for Phase 9!
   - Because $\left(\frac{-314}{13}\right) = -1$, adding **`p = 13`** kills `n = 26` instantly!
5. **`{5, 7, 13}` Hits `38,220 / 38,220 = 100.00%` (Strictly mod `36`!):**
   - Density: **`36 / 455 ≈ 7.912%`** of all $\mathbb{N}$, covering **`12.5%` of all primes $6n + 1$**.
   - Empirical pre-audit: **`10,000 / 10,000` qualifying primes passed (`0` failures)**.
   - Smallest Dirichlet witness: **`r₀ = 73 mod 2730`** (`n₀ = 12`, prime, `73 % 6 = 1`, `% 5 = 3`, `% 7 = 3`, `% 13 = 8`, `gcd(73, 2730) = 1`).

#### Architecture Innovations Making Lean 4 Verification Fast & Clean
- **Zero-Tie-Breaking Closed-Cone Carathéodory Farkas:** Every global operator (`32` operators across `p ∈ {3, 5, 7, 13}`) is certified with exact ≤ 3-term Farkas refutations (`farkas_impossible`), eliminating any need to formalize deterministic `weylNorm` tie-breaking or 2D hyperplane arrangements in Lean!
- **Lazy Mod-36 Compression (`703.8×` reduction):** Across `1,564` `W_4` slots (`391 × 4`), **`1,290 / 1,564` (`82.5%`)** close purely mod `12` (zero `R_3` lifts!), leaving only `640` uncovered mod-12 classes lifted to mod `36` (`35,180` m12 mats + `1,046` r3 mats).
- **Compact Layer 2 & Layer 3 Certificate (`certificates/phase8_split_walk_5713.json`, `377,652` B):**
  - Layer 2 (`391 → 409`): `7` hops, `18` states, 100% 1-matrix decoupled.
  - Layer 3 (`409 → 420`, `1,001` triples): `993` decoupled `C/13 → W*` + `7` tiny multi-matrix Farkas triples (**only `13` 3-term Farkas inequalities total!**) + `1` final self-avoiding triple `(0, 14, 63)` (`op = 12`).
- **6-File Parallel Shard & Key-List Layout:** Splitting `W_4` into `S1..S4` (`98, 98, 98, 97` states, `20` `decide +kernel` batches of `5` states per shard) with per-batch `batch_sound` + compact `shard{k}Keys` meant all 4 shards built in parallel in **`173s`** and `SplitWalk5713.lean` never unfolded the 36,226 slot matrices!

#### Lean 4 & Build Pitfalls Hit and Resolved in Phase 8
| Issue Hit | Root Cause | Fix Applied |
| :--- | :--- | :--- |
| Accidental `v4.38.0-rc2` rebuild of 18,272 Mathlib targets | Running `lake --dir a160324-target1` from parent dir picked up global default toolchain instead of `a160324-target1/lean-toolchain` (`v4.36.0`) | Restored `v4.36.0` cache via `lake exe cache get` inside `a160324-target1` (`0` downloads, `4` cached files unpacked); adopted strict rule: **always `Set-Location a160324-target1` before `lake`** |
| `SplitWalkCore.lean` `whnf` timeouts in `m36c_hit_sound` & `w4_state_sound` | `omega` over `Nat.div` / `Int.emod` and `nlinarith` unfolding `let`-bound `OR3M` | Extracted `m36c_wrap_sound` using `Int.mul_ediv_add_emod` + `linarith`; replaced `nlinarith` with `nonneg_of_mul_nonneg_right` + `linarith` |
| `module` mode visibility & `maxRecDepth` in `W4_S1` | `private def s1_data0` referenced from public `shard1Data`; 20-way `++` hit `maxRecDepth` | Eliminated `shard1Data` concatenation via per-batch `batch_sound` + public `s{k}_keys{i}` / `shard{k}Keys` |
| `SplitWalk5713.lean` >300s hang on `cov_bad_*` | `l3DecAll.any` performed `91 × 993 × 11 ≈ 994,000` kernel comparisons | Grouped `l3DecG0..10` by bad `(s5, s7)` sorted by `s13` and replaced linear scan with an **`O(91)` `allDecInRange` recursive checker** |
| `if_pos`/`if_neg`, `Nat.beq_eq_true_eq`, `List.findIdx_spec`, `&&`/`let` `rcases` parsing | Lean `4.36.0` deprecations and `-DwarningAsError=true` | Replaced with `simp`, `Nat.beq_eq`, 10-line induction `findIdx_sat`, exact `&&`/`let` `rcases` grouping, and `decide` after `rw [show ... by omega]` |

#### Phase 8 Headline Theorems (`[propext, Classical.choice, Quot.sound]`)
- `OeisA160324.m3_of_two_wall_cone` (exact 2-wall quarter-sphere reduction for `m = 3`)
- `OeisA160324.SplitWalk5713.tangent_line_sound` (exact `p`-element tangent-line theorem)
- **`OeisA160324.conjecture5_m3_split_5_7_13`** (`36/455 ≈ 7.912%` of all `ℕ`, `r = 0`)
- **`OeisA160324.conjecture1_split_5_7_13`** (`0 < a n` on the same `36/455` class, `12.5%` of all primes `6n + 1`)
- **`OeisA160324.conjecture1_infinitely_many_primes`** ($\forall N : \mathbb{N}, \exists n \ge N, \text{Nat.Prime } (6n+1) \land 0 < a(n)$, via Mathlib's `Nat.forall_exists_prime_gt_and_modEq` at `r₀ = 73 mod 2730`)

#### Phase 8 Verification Summary
- Immutability: `0` diff lines vs `phase7-v6` across all `14` prior `proofs/*.lean`, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, and `docs/WHITEPAPER_A160324_BILINGUAL.{md,tex,pdf}`.
- `lake build OeisA160324_SplitWalk5713 Challenge Solution`: Exit `0` (`18,298` jobs, `SplitWalk5713` built in `234s`).
- `scripts/verify_lean.ps1 -ChangedOnly`: **`ALL LEAN CHECKS PASSED.`** (`20` modules clean, `CODE_BAD=[]`, `6` changed modules rechecked with `-DwarningAsError=true`, **`134` theorems** audited with standard axioms only).
- `pytest -v scripts/verify_witnesses.py`: **`9 passed in 0.27s`** (including `test_phase8_split_walk_5713_certificate`).
- Privacy scan: `0` local-path or private tracking-URL hits across all `13` new/modified tracked files.

### Phase 8A / 8B Reconnaissance Diagnostics (2026-12-29) — Read-Only Go/Pivot Gates
Zero `.lean` files were edited; both scripts are archived under `colab_jobs/` with sanitized JSON certificates under `certificates/`:

- **Phase 8A.1 (`colab_jobs/probe_phase8a_split_expand.py` → `certificates/phase8a_split_expand_recon.json`, `167.14 s`):**
  - Verified exact projective state counts `p(p+1)/2` directly (`3→6, 5→15, 7→28, 11→66, 13→91, 17→153`).
  - **Route A2 (`{13, 17}`, `13,923` states):** skipped due to CI budget — 500-state strided sampling projected `~53,687` slots / `36` shards / `~50.2 min` CI on `4tri` (and poor `W` rates on `0split`: `57.2%`, `2split`: `78.0%`).
  - **Route A1 (`{5, 13}` `4tri` base, `1,365` states):** reached `W_4 = 1,270 / 1,365` → avalanche `1,351 / 1,365` (`14` stubborn states, `5,080` slots, `80.08%` pure mod-12), with `p = 7` closing `392/392` decoupled (`surv = 0`), `p = 11` leaving `18/924`, and `p = 17` leaving `8/2,142`.
  - **Follow-up micro-probe on `B_14`:** multi-hop (`iter 1..10`) + full joint `(C₁, C₂, A₁, A₂, B₁, B₂, R₁, R₂)` Farkas + targeted `8tri`/`16tri` on `B_14` (`1,353/1,365`) still left `11/792` (`p = 11`) and `7/1,836` (`p = 17`) surviving triples. All `7` shared surviving triples sit directly on the `n = 11` (`M = 67`, `2M = 134`) sphere (e.g., `(7, 7, 6)`, `(-11, -2, -3)`, `(-11, -3, -2)`) where `(-134/p) = +1` for `p ∈ {5, 11, 13, 17}` while `(-134/7) = -1` kills them immediately — confirming a `mod 36` boundary gap around `n = 11`.
- **Phase 8B.1 (`colab_jobs/probe_phase8b_m4_complete.py` → `certificates/colab_phase8b_m4_complete.json`, `21.99 s`) — Clean PIVOT:**
  - Verified all `p + 1` primitive rank-1 `O(2, 5, 10; p)` Hecke operators and `p(p+1)/2` projective states for `p ∈ {3, 7, 11, 13, 17, 19, 23, 37, 41, 43}`, including universal `p = 3` (`4` ops, `6` states).
  - Phantom census (`N ≤ 50,000`): `7` nonneg exceptions (`max = 186`), `31` interior-cone phantoms (`max = 452`). `p_8` CRT audit: `0` forbidden residues for `p = 3` and `(10/p) = +1` (`13, 37, 41, 43`), `1` forbidden residue for `(10/p) = -1` (`7, 11, 17, 19, 23`).
  - **Root obstruction (`8`-vs-`48` symmetry deficit):** `O(2, 5, 10; 1)` has order `8` (diagonal sign flips only, vs. `48` for `m = 3`), and all `4` universal `p = 3` operators are 2D planar rotations (`R₃[0]` fixes `X`, `R₃[2]` fixes `Y`). Empirical failure rates follow Poisson decay: `{3, 13}` (`9` pts) `67.80%`, `{3, 7, 13}` (`27` pts) `38.00%`, `{3, 7, 11, 13}` (`81` pts) `7.33%`, reaching `0/300` only at `{3, 7, 11, 13, 17}` (`243` pts, `~25M` state tuples). `m = 4` Hecke-walk Lean work was formally pivoted/skipped.

### Phase 8C (`v7.0`) — Archival Release, 16-Declaration Palomar Bundle & Standalone Classical Package (2026-12-30)
- **Branch:** `phase8-v7` (keeping `main` at `78a880c8` and `phase7-v6` at `eb67f29` untouched).
- Upgraded `lakefile.toml` to `version = "7.0.0"`, `Challenge.lean` / `Solution.lean` / `comparator.json` / `formalization.yaml` to **`16` flagship declarations** (adding `conjecture1_split_5_7_13` and `conjecture1_infinitely_many_primes`), `.zenodo.json` / `CITATION.cff` to `7.0.0`, `README.md` / `WALKTHROUGH.md` / bilingual monograph PDF to `v7.0`, and authored `docs/MATHLIB4_STACKED_PR_PLAN.md` (6-module reference decomposition).
- In alignment with Mathlib4's mid-2026 `#use-of-ai` standalone-repository guidance, extracted and published the deduplicated classical theorems as the standalone Reservoir-ready Lake package **`ClassicalNumberTheory`** (initially `v0.1.0`, now `v0.2.1` with `RegularForm123` / `4,280` LF lines across `7` modules): <https://github.com/yongkahfai/lean-classical-number-theory> (no direct reference to `ℝ`, `MeasureTheory`, or `FreeModule.PID`, Concept DOI: <https://doi.org/10.5281/zenodo.25778091>).
- Zero edits to any of the `20` `proofs/*.lean` modules (`19,009` exact LF lines, `134` audited theorems).

### Phase 9A (`v8.0-wip`) — Conjecture 2 for All `m ≥ 8` and All `n : ℕ` (2026-12-30)
- **Branch:** `phase9-v8` (`c793b7f`, branched off `phase8-v7` `a8442ea`; `main`, `phase7-v6`, and `phase8-v7` untouched).
- **New Module:** `proofs/OeisA160324_Conjecture2AllLargeM.lean` (`1,406` exact LF lines, `85,769` bytes, `module\n`, UTF-8 no BOM, LF-only) — **`5` new audited theorems (`139` total across `21` modules, `20,415` exact LF lines)**.
- **Proof Architecture (Symmetric Outside-In Pairing + Nathanson Lemma + Polygonal Buffer Engine):**
  - `symmetric_pairing_pair`: exact index-cancelling identity $p_{m+1+i}(x) + p_{2m-i}(x) = (3m-3)T(x) + 2x$ reducing four outer pairs to a single `CauchyPolygonal.nathanson_cauchy_lemma` call.
  - `conjecture2_large_ge_13`: uniform linear threshold proving `Conjecture2At m n` for all `m ≥ 13` and `n ≥ 650 * (3m - 3)` using `b4, b5 ∈ {false, true}`, `j ≤ 4`, and `r ≤ m - 10`.
  - `conjecture2_all_m_ge_20`: certificate-free closure for all `m ≥ 20` and all `n : ℕ`, stitching `conjecture2_quadratic` (`n ≤ 3m`), 2-step `conjecture2_buffer_extend` (`X₁ = m - 9`, `X₂ = ⌊(m² - 18m + 88)/2⌋`) for `20 ≤ m ≤ 39`, `conjecture2_quintic` for `m ≥ 40`, and `conjecture2_large_ge_13`.
  - `m ∈ {8, 9, 10, 11, 12}` compact residue-table large-`n` engine + tiny `[2m, U₀]` prefix bases (`wits_m8` chunked into 4×63-item blocks `wits_m8_c0..c3` to stay inside default `maxRecDepth`) extended via `conjecture2_buffer_extend`, and `m ∈ {13..19}` tiny prefix bases reaching `n ≥ 650 * (3m - 3)`.
  - **`conjecture2_all_m_ge_8`** ($\forall m, n : \mathbb{N},\; 8 \le m \to \text{Conjecture2At } m\; n$) and **`conjecture2_m5_and_all_ge_8`** ($\forall m, n : \mathbb{N},\; (m = 5 \lor 8 \le m) \to \text{Conjecture2At } m\; n$), reducing unrestricted Conjecture 2 (`∀ m > 2, ∀ n : ℕ`) to the four small orders `m ∈ {3, 4, 6, 7}`.
- **Phase 9B.1 Read-Only Probe Summary (`m = 6, 7`, zero `.lean` edits):**
  - Identified shared regular-ellipsoid sub-triple **`(8, 10, 11)` → `X² + 2Y² + 3Z² = 144n + 227`** (`det = 6`, class number `1`, zero local obstructions, `118` exceptions ≤ `10,000`, max `5,545`) leaving `(7, 9, 12)` for `m = 6` and `(9, 12, 13, 14)` for `m = 7`.
  - Smaller single-order candidates: `m = 7` `(8, 10, 14)` → `X² + 2Y² + 3Z² = 48n + 93` (`179` exc ≤ 10k, max `8,879`); `m = 6` `(7, 10, 12)` → `X² + 2Y² + 5Z² = 80n + 127` (`128` exc ≤ 10k, max `7,461`), `(7, 10, 11)` → `2X² + 5Y² + 10Z²` (reusing `DicksonRegular2510`, `70` exc ≤ 10k, max `6,534`); shared `(8, 9, 10)` (reusing `m7_orthogonal_sphere_int`, `75` exc ≤ 10k, max `3,828`).
  - Verified 2-variable smooth Hensel primes `< 45` for remaining pairs (e.g., `(11, 12)`: `[7, 11, 13, 19, 23, 37, 41]`; `(13, 14)`: `[7, 17, 19, 23, 29, 37, 41, 43]`; `(11, 14)`: `[7, 13, 19, 31, 37, 43]`).
- **Build Pitfalls Resolved:** Chunked `wits_m8` (`249` entries) into `63`-entry blocks to avoid `maxRecDepth`; copied `private` helpers `winFree_to_c2` / `winFree_of_slack` locally; used `linarith only` / `nlinarith only` and avoided `push_cast` over truncating `ℕ` division (`s ^ 2 / 6`); tightened `conjecture2_large_ge_13` quadratic algebra (`s^2 - 54s - 255 ≥ 2s` for `s ≥ 62`).

### Phase 9B (`v8.0-wip`) — Regular Form `X² + 2Y² + 3Z²` & Conjecture 2 for All `m ≥ 5` (2026-12-30)
- **Branch:** `phase9-v8` (`8c6964a`, off `c793b7f`; `main`, `phase7-v6`, and `phase8-v7` untouched).
- **New Modules (`2` files, `2,983` exact LF lines — `23` total modules, `23,398` total lines, `146` audited theorems):**
  - `proofs/RegularForm123.lean` (`1,203` exact LF lines, `61,637` bytes) — `2` audited theorems
  - `proofs/OeisA160324_Conjecture2M6M7Complete.lean` (`1,780` exact LF lines, `154,577` bytes) — `5` audited theorems
- **Candidate A vs. Candidate B Diagnosis (`colab_jobs/probe_phase9b_m67.py` → `certificates/phase9b_m67_recon.json`, `3.937 s`):**
  - **Candidate A — Shared `(8, 9, 10)` orthogonal sphere (`S² + T² + U² = 2(336n + 451)`):** No-go for compact pure-kernel cover — `258,048` effective CRT classes required a `768` matrix/cone lower bound.
  - **Candidate B — Shared `(8, 10, 11)` regular ellipsoid (`X² + 2Y² + 3Z² = 144n + 227`, `det = 6`):** With maximal-order reduced `O(1, 2, 3)` similarities (`R / gcd(D, entries)`) breaking the unreduced Cayley parity lock, the effective CRT space shrinks to just **`288 = 16 × 18` classes**. At **`D = 11,951 = 17 × 19 × 37`**, a **`4tri` partition of `96` matrices (`24` mats/cone)** achieved `100.0%` coverage with `0` empirical failures across `10,000` values of `k`, `500/500` Ankeny `det = 6` checks, and smooth 2-variable Hensel lifting at `q ∈ {17, 19, 37}` for `p₉ + p₁₂`.
- **Crucial `diag(1, 1, 6)` Separation (`RegularForm123.lean`):**
  - Standard mod-8 reasoning does **not** rule out `diag(1, 1, 6)` because `11 = 2² + 1² + 6·1² ≡ 3 (mod 8)`.
  - Instead, we used a 3-line **mod-3 isotropic-outside-radical unimodular invariant**: `∃ v, 3 ∣ Q_G(v) ∧ ¬ (∀ i, 3 ∣ (G *ᵥ v) i)`. On the Ankeny `det = 6` Gram matrix `[[M, 0, 1], [0, q, b], [1, b, c]]` (`M ≡ 11 ≡ 2 mod 3`, `q ≡ 1 mod 24`), `v = ![1, 1, 0]` gives `Q_G(v) = M + q ≡ 0 (mod 3)` while `(G *ᵥ v) 0 = M ≡ 2 ≢ 0 (mod 3)`. On `diag(1, 1, 6)`, `3 ∣ (x² + y² + 6z²)` forces `3 ∣ x ∧ 3 ∣ y`, forcing `3 ∣ (diag(1, 1, 6) *ᵥ v) i` for all `i` — instant contradiction. Both reduced `m₁ = 2` classes are even-valued, contradicting odd `G 0 0 = M`.
- **Phase 9B Headline Theorems (`[propext, Classical.choice, Quot.sound]`):**
  - `RegularForm123.genus_1_2_3_represents_diag` and `RegularForm123.regular_1_2_3_of_mod_24` (Minkowski-free representation by `X² + 2Y² + 3Z²` for `M % 24 = 11`; the genus lemma avoids real analysis, the representation theorem uses Mathlib's Dirichlet theorem).
  - `OeisA160324.subtriple_8_10_11_pos_density_11951` (`∀ k : ℕ, ∃ x y z : ℕ, p₈(x) + p₁₀(y) + p₁₁(z) = 142826401 * k + 82323549`).
  - `OeisA160324.poly9_add_poly12_surj_mod_142826401` (3-prime smooth Hensel + CRT surjectivity of `p₉ + p₁₂` mod `17² × 19² × 37²`).
  - `OeisA160324.conjecture2_m6_all_nat` (`∀ n : ℕ, Conjecture2At 6 n`, packed base-128 witnesses `small=7`, `4var=5539`, `3var=1455` + 3-step `poly_step_cover_9b` up to `578,957,059,289,886,437 ≥ 1.734e17`).
  - `OeisA160324.conjecture2_m7_all_nat` (`∀ n : ℕ, Conjecture2At 7 n`, packed base-128 witnesses `small=17`, `4var=2484` + 3-step `poly_step_cover_9b` up to `810,588,984,691,265,801 ≥ 1.734e17`).
  - **`OeisA160324.conjecture2_all_m_ge_5`** (`∀ m n : ℕ, 5 ≤ m → Conjecture2At m n`), reducing Zhi-Wei Sun's unrestricted Conjecture 2 (`∀ m > 2, ∀ n : ℕ`) to just the two orders **`m ∈ {3, 4}`**.

### Phase 9C (`v8.0`) — Final Archival Release & 15-Declaration Palomar Bundle (2026-12-30)
- **Branch:** `phase9-v8` (keeping `main` at `78a880c8`, `phase7-v6` at `eb67f29`, `phase8-v7` at `a8442ea`, and all `23` `proofs/*.lean` files untouched).
- Upgraded `lakefile.toml` to `version = "8.0.0"`, `Solution.lean` (importing all `23` proof modules), `Challenge.lean` / `comparator.json` / `formalization.yaml` to **`15` non-redundant flagship declarations** (adding `RegularForm123.regular_1_2_3_of_mod_24` and `OeisA160324.conjecture2_all_m_ge_5`, replacing subsumed `conjecture2_m5_all_nat`, `conjecture2_cubic_sharpened`, and `conjecture2_degree_tower_sharpened`).
- Synced `.zenodo.json`, `CITATION.cff` (`8.0.0`), `README.md`, `WALKTHROUGH.md`, and the bilingual monograph (`docs/WHITEPAPER_A160324_BILINGUAL.{md,tex,pdf}`, adding Section 11 for Phase 9 and expanding the axiom audit table to all `146` audited theorems), compiled via `colab-mcp` XeLaTeX (`OVERFULL_COUNT=0`, `UNDEFINED_WARNINGS=0`).
- Verified all 6 local gates (`git diff 8c6964a -- proofs/` empty, `compare_transitive.lean` `mismatches=0`, `check-jsonschema v0.4`, `verify_lean.ps1 -ChangedOnly`, `pytest: 10 passed`, `PRIVACY_HITS=0`, `HYPE_HITS=[]`) and pushed ONLY `phase9-v8` to `origin`.

### Phase 10 (`v9.0-wip`) — Complete Resolution of Conjecture 2 for All `m ≥ 4` & Equivalence `conjecture2 ↔ conjecture1` (2026-12-30)
- **Branch:** `phase10-v9` (`8421b57`, off `phase9-v8` `05e5c35`; `main`, `phase7-v6`, `phase8-v7`, and `phase9-v8` untouched).
- **New Modules (`6` files, `3,379` exact LF lines — `29` total modules, `26,777` total lines, `152` audited theorems):**
  - `proofs/RegularForm123_ThreeMulOdd.lean` (`332` lines, `15,637` bytes; built `40s`) — `1` audited theorem
  - `proofs/OeisA160324_Conjecture2M4Base_S1.lean` (`577` lines, `130,528` bytes; built `6.3s`) — witness shard `[0..1,117]` (excl. `8` exceptions) + `[1,118..20,117]`
  - `proofs/OeisA160324_Conjecture2M4Base_S2.lean` (`541` lines, `128,382` bytes; built `7.7s`) — witness shard `[20,118..40,117]`
  - `proofs/OeisA160324_Conjecture2M4Base_S3.lean` (`541` lines, `128,378` bytes; built `7.6s`) — witness shard `[40,118..60,117]`
  - `proofs/OeisA160324_Conjecture2M4Base_S4.lean` (`521` lines, `122,847` bytes; built `7.2s`) — witness shard `[60,118..79,239]`
  - `proofs/OeisA160324_Conjecture2M4Complete.lean` (`867` lines, `42,656` bytes; built `42s`) — `5` audited theorems
- **Reconnaissance Certificate (`colab_jobs/probe_phase10_m4_c2.py` → `certificates/phase10_m4_c2_recon.json`, `46,236` bytes, `2.559 s`):**
  - Subtriple `[5, 6, 8]` with free variable `p₇(z)` maps to `U² + 2W² + 3V² = 6N + 3`.
  - `D = 125` (`D² = 15,625`, `c₀ = 7,812`, `threshold_n = 610,257,816`), `16tri` cover (`128` matrices = `[8] × 16`), `96` effective non-radical CRT classes, `primitive_rep_counts = {d5: 6, d25: 30, d125: 150}`.
  - Real-seed check: `5,001 / 5,001` (`0` failures); unified Ankeny `3m₀` check: `499 / 499` (`0` failures); `p₇` bijections verified mod `5², 5⁴, 5⁶`; base-witness bounds `[1,118..79,239]` (`78,122` entries, `max_x = 230`, `max_y = 199`, `max_w = 29`, `8` small exceptions `[4, 25, 82, 95, 130, 164, 206, 1117]` handled explicitly with `z = 1`).
- **Mathematical & Engineering Highlights:**
  - **`p₇` Mod `5^j` Bijection (`poly7_surj_mod_15625`):** Because $p_7(z) = z(5z-3)/2$ has derivative $5z - 3/2 \equiv 1 \pmod 5$ everywhere, $p_7 : \mathbb{Z}/5^j\mathbb{Z} \to \mathbb{Z}/5^j\mathbb{Z}$ is a bijection for every $j \ge 1$ (base $j=1$ is $z = r \bmod 5$; explicit Hensel step $t = q \bmod 5$).
  - **Signed `(p₅, p₆, p₈)` Ellipsoid Bijection & `D = 125` Cover (`subtriple_5_6_8_pos_density_125`):** Picking sign $s \in \{+1, -1\}$ so $4 \mid X - sY$ maps $(p_5, p_6, p_8)$ onto $U^2 + 2W^2 + 3V^2 = 6N + 3$ with exact `D`-orthogonal cone $(U+3V \ge 0,\; s(U-V) \ge 0,\; W \ge 0)$. All `128` reduced `O(1,2,3)` matrices satisfy $2 \mid R_{01}$, $2 \mid R_{21}$, and $4 \mid (R_{01} - R_{21})$, keeping the mod-`4` divisibility check sound across just `96` CRT classes.
  - **Unified Mod-`24m₀` Ankeny Construction (`RegularForm123_ThreeMulOdd.lean`):** Proves `regular_1_2_3_of_three_mul_odd` reusing `RegularForm123.genus_1_2_3_represents_diag` verbatim with zero `m₀ % 3` case split.
  - **Single-Step `Nat.findGreatest` Bridge + `Init`-Only `HexBigNat` Shards:** A single `p₇` step (`z ≤ 15,624`, max gap `78,121`) bridges `[1,118..610,257,816]` onto `[1,118..79,239]`, where `4` `Init`-only shards pack `200` 21-bit witnesses per hex `Nat` literal (`6.3–7.7s` compile time each under default `maxHeartbeats`).
- **Phase 10 Headline Theorems (`[propext, Classical.choice, Quot.sound]`):**
  - `RegularForm123.regular_1_2_3_of_three_mul_odd`
  - `OeisA160324.subtriple_5_6_8_pos_density_125`
  - `OeisA160324.poly7_surj_mod_15625`
  - `OeisA160324.conjecture2_m4_all_nat` ($\forall n : \mathbb{N},\; \text{Conjecture2At } 4\; n$)
  - `OeisA160324.conjecture2_all_m_ge_4` ($\forall m, n : \mathbb{N},\; 4 \le m \to \text{Conjecture2At } m\; n$)
  - `OeisA160324.conjecture2_iff_conjecture1` ($(\forall m > 2, \forall n : \mathbb{N},\; \text{Conjecture2At } m\; n) \leftrightarrow (\forall n : \mathbb{N},\; 0 < a(n))$)
- **Phase 10 Verification Summary:**
  - Immutability: `0` diff lines vs `phase9-v8` across all `23` prior `proofs/*.lean`, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, and `docs/WHITEPAPER_A160324_BILINGUAL.{md,tex,pdf}`.
  - Parallel `lake build` (6 new modules): Exit `0`, zero warnings (`18,301` jobs, `13s` cached).
  - `scripts/verify_lean.ps1 -ChangedOnly`: **`ALL LEAN CHECKS PASSED.`** (`29` modules clean of forbidden tokens, `6` changed modules rechecked with `-DwarningAsError=true`, **`152` audited theorems** strictly standard axioms).
  - `pytest -v scripts/verify_witnesses.py`: **`11 passed in 0.20s`**.
  - Headers & privacy: all `35` tracked `.lean` files verified `module\n` in git index (no BOM, `≤ 10,000` lines; `6` new files LF-only on disk), `PRIVACY_HITS=0`.

### Phase 10B (`v9.0`) — Final Archival Release & 16-Declaration Palomar Bundle (2026-12-30)
- **Branch:** `phase10-v9` (keeping `main` at `78a880c8`, `phase7-v6` at `eb67f29`, `phase8-v7` at `a8442ea`, `phase9-v8` at `05e5c35`, and all `29` `proofs/*.lean` files untouched).
- Upgraded `lakefile.toml` to `version = "9.0.0"`, `Solution.lean` (importing all `29` proof modules), and `Challenge.lean` / `comparator.json` / `formalization.yaml` to **`16` non-redundant flagship declarations** (replacing `conjecture2_all_m_ge_5` with `conjecture2_all_m_ge_4` and adding `conjecture2_iff_conjecture1`).
- Synced `.zenodo.json`, `CITATION.cff` (`9.0.0`), `README.md`, `WALKTHROUGH.md`, and the bilingual monograph (`docs/WHITEPAPER_A160324_BILINGUAL.{md,tex,pdf}`, adding Section 12 for Phase 10 and expanding Table 2 to all `152` audited theorems), compiled via `colab-mcp` XeLaTeX (`OVERFULL_COUNT=0`, `UNDEFINED_WARNINGS=0`).
- Verified all 6 local gates (`git diff 8421b57 -- proofs/` empty, `compare_transitive.lean` `mismatches=0`, `check-jsonschema v0.4`, `verify_lean.ps1 -ChangedOnly`, `pytest: 11 passed`, `PRIVACY_HITS=0`, `HYPE_HITS=[]`) and pushed ONLY `phase10-v9` to `origin`.

### Phase 11 (`v10.0`) — `{5, 13}` Mod-36 Split-Prime Same-Sphere Walk with Killers `{7, 29, 37, 41}` (`17.026%` of `ℕ`, `23.438%` of Primes) (2026-12-30)
- **Branch & Commits:** `phase11-v10` (Stage 11A: `83447b7fd5b3675925d3c5e6dca3dcb3f646a942`, Stage 11B: `c5633eced626e5aa54360f8d0f433f7922ef4e51`, off `phase10-v9` `78bb6f78`; `main`, `phase7-v6`, `phase8-v7`, `phase9-v8`, and `phase10-v9` untouched).
- **Modules (`20` new files, `7,659` exact LF lines, `1,381,518` bytes — `49` total modules, `34,436` exact LF lines, `157` audited theorems):**
  - `proofs/OeisA160324_SplitWalk513Core.lean` (`2,041` lines, `131,806` B)
  - `proofs/OeisA160324_SplitWalk513W4_S1.lean`..`S13.lean` (`S1..S9`: `277` lines each; `S10..S13`: `276` lines each; `3,597` lines total)
  - `proofs/OeisA160324_SplitWalk513WStar.lean` (`364` lines, `18,809` B)
  - `proofs/OeisA160324_SplitWalk513_K7.lean` (`124` lines, `6,980` B)
  - `proofs/OeisA160324_SplitWalk513_K29.lean` (`341` lines, `58,225` B)
  - `proofs/OeisA160324_SplitWalk513_K37.lean` (`321` lines, `64,180` B)
  - `proofs/OeisA160324_SplitWalk513_K41.lean` (`344` lines, `70,447` B)
  - `proofs/OeisA160324_SplitWalk513_7_29_37_41.lean` (`527` lines, `31,720` B) — `5` audited headline theorems
- **Generator & Certificate:** `colab_jobs/gen_phase11_split_walk_513.py` (100% self-contained in-repo, optional `--cache` defaulting to in-memory) → `certificates/phase11_split_walk_513.json` (`30,712` B, `37.03 s`).
- **Mathematical Architecture (Zero `mod 108`, Zero Square-Divisor Hypothesis):**
  - **`{5, 13}` shared `4tri` mod-36 base:** `W_4 = 1,270 / 1,365` states (`5,080` slots, `4,068` zero-`R₃` pure mod-12, `110,685` m12 mats, `3,942` r3 mats across `13` parallel shards).
  - **4-hop tangent-line avalanche:** `hops = [40, 25, 10, 6]` expands `W_4` → **`W* = 1,351 / 1,365`**, leaving `B_14 = 14` stubborn pairs.
  - **Exact mod-36 killer criterion & four killer primes:** For `p ≤ 61`, primes satisfying `(-14/p) ≤ 0` and `(-134/p) = -1` kill the `n = 11` (`2M = 134`) boundary sphere; `{7, 29, 37, 41}` cover `28,378` triples (`28,353` decoupled; `25` non-decoupled = **`50` Farkas certs** + **`5` Wave-1 `it1`**, `surv = 0`):
    - `p = 7`: `392/392` decoupled (`surv = 0`)
    - `p = 29`: `6,075/6,090` decoupled (`f2 = 4, f3 = 3, fr3 = 3, it1 = 5`, `30` Farkas certs, `surv = 0`)
    - `p = 37`: `9,836/9,842` decoupled (`f2 = 2, f3 = 4`, `14` Farkas certs, `surv = 0`)
    - `p = 41`: `12,050/12,054` decoupled (`f2 = 1, f3 = 3`, `6` Farkas certs, `surv = 0`)
  - **Kernel engineering:** operator-level bitmask (`escMaskP` / `opEscapesP`) and `O(p²)` sorted projective completeness (`sortedCovers`); `Nat.ModEq` + `Nat.Coprime.mul_dvd_of_dvd_of_dvd` + `List.countP` CRT bijection for exact rational densities over `Q = 20,016,815`.
- **Headline Theorems (`[propext, Classical.choice, Quot.sound]`):**
  - `OeisA160324.conjecture5_m3_split_5_13_killers_7_29_37_41` (`Conjecture5At 3 n`, `r = 0`)
  - **`OeisA160324.conjecture1_split_5_13_killers_7_29_37_41`** (`0 < a n`, zero square-divisor hypothesis)
  - `OeisA160324.conjecture2_m3_split_5_13_killers_7_29_37_41` (`Conjecture2At 3 n`)
  - **`OeisA160324.conjecture1_split_5_13_nat_density`** (`37,452 / 219,965 > 17 / 100 ≈ 17.0263%` of `ℕ`, `2.15×` Phase 8)
  - **`OeisA160324.conjecture1_split_5_13_prime_density`** (`15 / 64 = 23.4375%` of coprime/prime classes `6n + 1`, `93.75%` of the `{5, 13}` `25%` ceiling)
- **Empirical pre-audit:** `10,000 / 10,000` qualifying primes `6n + 1` (`max_n = 182,401`, `max_prime = 1,094,407`, `0` failures).
- **Stage 11B (`v10.0` Archival Release & Comparator Bundle):** bumped `lakefile.toml` to `10.0.0`, `.github/workflows/lean_ci.yml` to `timeout-minutes: 120`, `Solution.lean` (re-exporting all 18 flagship declarations), `Challenge.lean` / `comparator.json` / `formalization.yaml` (`18` flagship declarations, replacing `conjecture1_split_5_7_13` with the 3 Phase 11 headline theorems), `CITATION.cff`, `.zenodo.json`, `README.md`, `WALKTHROUGH.md`, and compiled the `v10.0` bilingual monograph PDF via `colab-mcp` XeLaTeX; pushed to `origin/phase11-v10` (`c5633ec`).

### Phase 11 (`v10.1`) — Academic Corrections, Prior-Work Audit, Conjecture 5 Disproof Status & CI `pipefail` Closeout (2026-12-31)
- **Branch:** `phase11-v10` (starting from `c5633eced626e5aa54360f8d0f433f7922ef4e51`; `main` untouched at `78a880c8` until corrected Linux CI passes green). Zero edits to any of the `49` verified `proofs/*.lean` files; comment-only edits to `Challenge.lean`/`Solution.lean`.
- **Independent Audit Fixes Applied:**
  1. **Conjecture 5 status & quantifier (`C1`, `C2`):** Replaced every claim calling unrestricted Conjecture 5 "open" with its true status — disproved in Lean 4 at `m = 33` (polygonal orders `34, 35, 36`) by `lefttosolve2/open-math-agents#15250` (merged Nov 28, 2026), tracked upstream in `google-deepmind/formal-conjectures#10965` (approved Dec 23, 2026) — while noting our `m = 3, 4, 5` positive-density progressions remain valid partial results. Restored the omitted "for all sufficiently large `n`" quantifier.
  2. **Prior-work citations & calibration (`H1`, `M4`):** Cited Zhi-Wei Sun (`arXiv:0905.0635`, 2009 — already proved `m = 3` when negative/generalized indices are allowed), `lefttosolve2/open-math-agents` (Conjecture 2 `m ≥ 4` & reduction PRs `#95512` Nov 30, `#110705`, `#239245`, `#110140`, `#16279`, `#27384` through Dec 10, 2026; Conjecture 1 `#288559` `23/35` Dec 15 & `#409735` `371/455` Dec 30, 2026; Conjecture 5 disproof `#15250` Nov 28; Conjecture 4 PR `#292832`, then open), Yi Yu (Dec 3, 2026: `Zenodo 24769126` for Conjecture 2 at `m ≥ 22`, `Zenodo 24803509` for Conjecture 4; description corrected 2027-01-01), and `Ranbaixin/a160324-square-divisors` (all square divisors `d > 1`, `~8.8%` of `ℕ`). Framed Conjecture 2 (`m ≥ 4` & reduction) as an independent Lean 4 formal proof (never "real-free" in this repo, since `GaussEureka.lean` imports Mathlib real analysis / measure theory). Narrowed `DicksonRegular2510`/`RegularForm123` to congruence-class representation theorems. Noted `v5.0.0` Palomar submission withdrawal and closure of `formal-conjectures#12029`.
  3. **Concept DOI (`M1`), AI disclosure (`M2`), CI `pipefail` (`M3`), & M5 caveat:** Standardized repository DOI on Concept DOI `10.5281/zenodo.25709353` (and `ClassicalNumberTheory` on `v0.2.0` / Concept DOI `10.5281/zenodo.25778091`); added explicit Gemini / Google Antigravity disclosure across `README.md`, whitepaper, and chronicle; added `shell: bash`, `set -euo pipefail`, and exact `157`-theorem count check to `.github/workflows/lean_ci.yml`; documented the single-modulus scan caveat for `colab_phase8_mysteries.json`.
  4. **Stale counts & whitepaper PDF rebuild:** Updated Section 1 Scope Boundary (`conjecture5_m3_split_5_13_killers_7_29_37_41`), Section 7.5 CI stats (`49` modules, `34,436` lines, `157` theorems, `12 passed`), Phase 4 "even classes" wording, and bumped `lakefile.toml`, `CITATION.cff`, and `.zenodo.json` to `10.1.0` (`v10.1`). Rebuilt `docs/WHITEPAPER_A160324_BILINGUAL.pdf` via two-pass XeLaTeX on Colab (`OVERFULL_COUNT=0`, `UNDEFINED_WARNINGS=0`).

### Text corrections on `main` after `v10.1` (2026-12-31)
- Text and metadata only, prepared with assistance from Claude Code. No Lean file changed and the version stays `10.1.0`.
- Corrected the title and journal reference of `arXiv:0905.0635` (*On universal sums of polygonal numbers*, Sci. China Math. 58 (2015), 1367–1396).
- Updated the branch dashboard, and the `ClassicalNumberTheory` references to `v0.2.1` (`4,280` LF lines).
- Described `formal-conjectures#10965` as an approved pull request that is not yet merged.
- Rebuilt `docs/WHITEPAPER_A160324_BILINGUAL.pdf` on Colab with three XeLaTeX passes (22 pages, no overfull boxes or undefined references).

### Dependency trace, wording, and foundation citations (2027-01-01)
- **Branch:** `phase11-v10`, first moved forward to `main` at `762bd3a`. Text and metadata only, prepared with assistance from Claude Code. No Lean file changed and the version stays `10.1.0`.
- Traced the constants in the compiled proof terms of 18 modules. The 3D Hermite and genus-reduction lemmas do not reach `Real`, `Complex`, `LSeries`, or `MeasureTheory`. `dickson_2_5_10_of_mod_40`, `regular_1_2_3_of_mod_24`, and `regular_1_2_3_of_three_mul_odd` reach all four through Mathlib's Dirichlet theorem, so the earlier description of their modules as "real-free" was too broad and has been removed.
- `gauss_eureka`, `legendre_sum_three_squares_iff`, `nathanson_cauchy_lemma`, and `cauchy_polygonal_number_theorem` use both Dirichlet's and Minkowski's theorems. The soundness lemmas of the split-prime walk reach `Real` only through Mathlib's norm on `ℤ`.
- For the split-prime and Conjecture 2 headline theorems, whose modules were not compiled on the tracing machine, the dependencies were read from the lemmas their source calls.
- Added earlier formalizations of the classical foundation theorems to `README.md`, `formalization.yaml`, and the whitepaper, separate from the prior work on the A160324 conjectures.
- The whitepaper `.md` and `.tex` were updated, and `docs/WHITEPAPER_A160324_BILINGUAL.pdf` (23 pages) was rebuilt from the `.tex` with three XeLaTeX passes on Colab (`OVERFULL_COUNT=0`, `UNDEFINED_WARNINGS=0`).

### Whitepaper reorganized by topic (2027-01-01)
- Rewrote the whitepaper by topic instead of by phase, with a section on the common method, a worked example that can be checked by hand, a glossary, and a table comparing each result with earlier work. Module sizes, certificate data, and the audited theorem list moved to appendices. Phase-by-phase detail stays in this file. Prepared with assistance from Claude Code; no Lean file changed.
- Corrected two figures: the gain of `conjecture2_degree_tower_sharpened` over the earlier tower is $8^{2^t-1}$, that is $512$ at $t=2$ and about $3.5\times10^{13}$ at $t=4$ (the text had $3.28\times10^4$ and $1.80\times10^{13}$). The Lean theorem was not affected.
- Stated that earlier formal proofs contain the Conjecture 1 results of this repository, corrected the description of Yi Yu's two preprints, and recorded that PR `lefttosolve2/open-math-agents#292832` was merged on Dec 31, 2026.

---

## Complete Module & Certificate Inventory (`v10.1` on `main`)

### Proof Modules (`proofs/*.lean`, `49` files, `34,436` lines)
| Module | Lines | Phase | Audited Theorems (Cumulative) |
| :--- | ---: | :---: | :---: |
| `proofs/GaussEureka.lean` | 1,010 | 1 | 2 |
| `proofs/OeisA160324_Target1.lean` | 355 | 1 | 12 (14) |
| `proofs/OeisA160324_Quadratic.lean` | 641 | 2 | 5 (19) |
| `proofs/OeisA160324_SuperQuadratic.lean` | 1,115 | 3 | 15 (34) |
| `proofs/OeisA160324_SquareDivisors.lean` | 1,959 | 4 | 18 (52) |
| `proofs/LegendreThreeSquares.lean` | 351 | 5 | 4 (56) |
| `proofs/OeisA160324_MultiLayer.lean` | 1,657 | 5 | 23 (79) |
| `proofs/CauchyPolygonal.lean` | 683 | 6 | 7 (86) |
| `proofs/OeisA160324_EllipsoidAndC3.lean` | 761 | 6 | 17 (103) |
| `proofs/OeisA160324_OnePercentDensity.lean` | 2,390 | 7a | 11 (114) |
| `proofs/OeisA160324_M5PositiveDensity.lean` | 815 | 7b | 3 (117) |
| `proofs/DicksonRegular2510.lean` | 1,111 | 7c | 2 (119) |
| `proofs/OeisA160324_M4PositiveDensity.lean` | 646 | 7c | 5 (124) |
| `proofs/OeisA160324_Conjecture2M5Complete.lean` | 1,422 | 7d | 5 (129) |
| `proofs/OeisA160324_SplitWalkCore.lean` | 1,897 | 8 | 2 (131) |
| `proofs/OeisA160324_SplitWalkW4_S1.lean` | 276 | 8 | *(via `SplitWalk5713`)* |
| `proofs/OeisA160324_SplitWalkW4_S2.lean` | 276 | 8 | *(via `SplitWalk5713`)* |
| `proofs/OeisA160324_SplitWalkW4_S3.lean` | 276 | 8 | *(via `SplitWalk5713`)* |
| `proofs/OeisA160324_SplitWalkW4_S4.lean` | 275 | 8 | *(via `SplitWalk5713`)* |
| `proofs/OeisA160324_SplitWalk5713.lean` | 1,093 | 8 | 3 (134) |
| `proofs/OeisA160324_Conjecture2AllLargeM.lean` | 1,406 | 9A | 5 (139) |
| `proofs/RegularForm123.lean` | 1,203 | 9B | 2 (141) |
| `proofs/OeisA160324_Conjecture2M6M7Complete.lean` | 1,780 | 9B | 5 (146) |
| `proofs/RegularForm123_ThreeMulOdd.lean` | 332 | 10 | 1 (147) |
| `proofs/OeisA160324_Conjecture2M4Base_S1.lean` | 577 | 10 | *(via `Conjecture2M4Complete`)* |
| `proofs/OeisA160324_Conjecture2M4Base_S2.lean` | 541 | 10 | *(via `Conjecture2M4Complete`)* |
| `proofs/OeisA160324_Conjecture2M4Base_S3.lean` | 541 | 10 | *(via `Conjecture2M4Complete`)* |
| `proofs/OeisA160324_Conjecture2M4Base_S4.lean` | 521 | 10 | *(via `Conjecture2M4Complete`)* |
| `proofs/OeisA160324_Conjecture2M4Complete.lean` | 867 | 10 | 5 (152) |
| `proofs/OeisA160324_SplitWalk513Core.lean` | 2,041 | 11 | *(via `SplitWalk513_7_29_37_41`)* |
| `proofs/OeisA160324_SplitWalk513W4_S1.lean`..`S9.lean` (`9` files) | 2,493 | 11 | *(via `SplitWalk513_7_29_37_41`)* |
| `proofs/OeisA160324_SplitWalk513W4_S10.lean`..`S13.lean` (`4` files) | 1,104 | 11 | *(via `SplitWalk513_7_29_37_41`)* |
| `proofs/OeisA160324_SplitWalk513WStar.lean` | 364 | 11 | *(via `SplitWalk513_7_29_37_41`)* |
| `proofs/OeisA160324_SplitWalk513_K7.lean` | 124 | 11 | *(via `SplitWalk513_7_29_37_41`)* |
| `proofs/OeisA160324_SplitWalk513_K29.lean` | 341 | 11 | *(via `SplitWalk513_7_29_37_41`)* |
| `proofs/OeisA160324_SplitWalk513_K37.lean` | 321 | 11 | *(via `SplitWalk513_7_29_37_41`)* |
| `proofs/OeisA160324_SplitWalk513_K41.lean` | 344 | 11 | *(via `SplitWalk513_7_29_37_41`)* |
| `proofs/OeisA160324_SplitWalk513_7_29_37_41.lean` | 527 | 11 | 5 (**157**) |
| **Total (`49` modules)** | **34,436** | **1–11** | **157** |

### Archived Standalone Classical Snapshots (`artifacts/*.lean`)
- `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines) — Complete Legendre Three-Square Theorem
- `artifacts/CauchyPolygonal_MathlibPR.lean` (`2,258` lines) — Complete Fermat–Cauchy Polygonal Number Theorem
- *(Superseded for distribution by the deduplicated standalone Reservoir package [`ClassicalNumberTheory` `v0.2.1`](https://github.com/yongkahfai/lean-classical-number-theory), Concept DOI: <https://doi.org/10.5281/zenodo.25778091>.)*

### JSON Verification Certificates (`certificates/*.json`, `18` files)
| Certificate | Bytes | Scope |
| :--- | ---: | :--- |
| `bounded_witnesses_smoke.json` | 36,874 | Bounded smoke witnesses |
| `window_coverage_summary.json` | 4,268 | Local window coverage summary |
| `window_coverage_summary_colab.json` | 3,004 | Colab window coverage (`N_tri(m) = 2m+1`) |
| `colab_deep_verification.json` | 2,997 | `27,000,017` `(m, n)` pairs (`0` failures) |
| `colab_superquadratic_recon.json` | 9,273 | Phase 3 `7,140` canonical triples (`0` violations) |
| `colab_phase4_sqdiv_recon.json` | 8,277 | Phase 4 `9.67M` sphere checks + `d=49,35` covers |
| `colab_phase5_multilayer_recon.json` | 76,549 | Phase 5 `1,470` `R₃` triples + 6-modulus union |
| `colab_phase6_recon.json` | 50,159 | Phase 6 291-node Cauchy chain, `m=4,5`, `C3` `1..30` |
| `colab_phase7_recon.json` | 404,577 | Phase 7a `L13` (`1.01318%`) + `C3` `1..100` |
| `colab_phase7b_m5_probe.json` | 228,747 | Phase 7b `m=5, d=299` `4tri` cover (`388` mats) |
| `colab_phase7c_m4_probe.json` | 77,536 | Phase 7c `m=4, D=1309` `8tri` cover (`140` mats) |
| `colab_phase8_mysteries.json` | 5,734 | Phase 7d 3-in-1 local obstruction & split-prime probe |
| `phase8_split_walk_5713.json` | 377,652 | Phase 8 `{5,7,13}` `38,220/38,220` + `10k` primes (`0` fails) |
| `phase8a_split_expand_recon.json` | 15,497 | Phase 8A.1 Route A1/A2/`{5,11,13}` split-prime recon |
| `colab_phase8b_m4_complete.json` | 32,229 | Phase 8B.1 `O(2,5,10;p)` Hecke recon & `8`-vs-`48` pivot |
| `phase9b_m67_recon.json` | 24,633 | Phase 9B `(8,10,11)` `D=11,951` `4tri` cover (`96` mats, `0` fails) |
| `phase10_m4_c2_recon.json` | 46,236 | Phase 10 `(5,6,8)` `D=125` `16tri` cover (`128` mats, `0` fails) + `p₇` mod `5⁶` |
| `phase11_split_walk_513.json` | 30,712 | Phase 11 `{5,13}` + `{7,29,37,41}` `37,452/219,965` (`17.026%` of `ℕ`, `15/64` of primes, `10k` primes `0` fails) |

---

## Distilled Engineering & Mathematical Playbook

1. **Colab-first reconnaissance saves orders of magnitude of Lean effort:** Every major theorem (6-perm thresholds, regular ellipsoid `2X²+5Y²+10Z²`, `d=299`, `Δ=1309`, phantom census `n=26`, `{5,7,13}` closure) was discovered and stress-tested in seconds with Python before writing a single line of Lean.
2. **Skeleton-first compilation:** Compile core logic & soundness theorems with `-DwarningAsError=true` *before* emitting data shards.
3. **Avoid `termination_by` in anything Palomar may compare:** Use primitive/structural recursion or explicit integer formulas (`bonf2Q`, `allDecInRange`) so `compare_transitive.lean` never trips on synthesized `._proof_*` terms.
4. **Keep `decide +kernel` checks $O(n)$, never $O(n^2)$:** Pre-sort lists (`allDecInRange`), use row bitmasks (`w4Row`, `wRow1..7`), and isolate heavy data behind `shard{k}Keys` + `batch_sound` so downstream files never unfold raw matrix tables.
5. **Closed-cone Farkas beats tie-breaking geometry:** Certifying `O_3(ℤ)` Weyl-chamber reachability with ≤ 3-term integer Farkas certificates eliminated entire subsystems of hyperplane arrangement proofs.
6. **Guard the Lean toolchain path:** Always `Set-Location a160324-target1` before running `lake`—never invoke `lake --dir` from the parent directory.
7. **Always verify exact line counts and privacy before committing:** Keep zero local paths, zero private draft documents, and zero private tracking URLs in git.
8. **Mandatory Gate-0 & Pre-Release Prior-Work Audit Protocol (`H2`):** Before starting any new conjecture phase and before every archival release, run a deep search across (a) `google-deepmind/formal-conjectures` PRs and issues, (b) `lefttosolve2/open-math-agents` (searching by step/problem names as well as OEIS ID), (c) Palomar Registry, (d) arXiv, (e) Zenodo, and (f) OEIS — confirming open/disproved status, merged formalizations, and accurate citations before claiming novelty.

---

## Open Problems & Current Status (`v10.1`)

1. **Unrestricted Conjecture 1 (`∀ n ∈ ℕ, 0 < a n` — OPEN):** Formalized here on **`37,452/219,965 ≈ 17.0263%`** of $\mathbb{N}$ (**`15/64 = 23.4375%`** of coprime/prime classes $6n+1$) via `{5, 13}` + `{7, 29, 37, 41}` (Phase 11), plus `36/455 ≈ 7.912%` (`12.5%` of primes) via `{5, 7, 13}` (Phase 8), `conjecture1_infinitely_many_primes`, and `> 1.013%` via `L13`. Prior merged Lean 4 work in `lefttosolve2/open-math-agents` covers `23/35` (`#288559`, Dec 15, 2026) and `371/455` (`#409735`, Dec 30, 2026), and `Ranbaixin/a160324-square-divisors` covers all square divisors `d > 1` (`~8.8%` of `ℕ`). These earlier results contain all the Conjecture 1 results listed here. Note Zhi-Wei Sun (`arXiv:0905.0635`, 2009) already proved `m = 3` when negative/generalized indices are allowed.
2. **Conjecture 2 (general `m ≥ 3` — OPEN at `m = 3`):** Independently proved here for **ALL `m ≥ 4`** (`conjecture2_all_m_ge_4`, zero exceptions across all `n : ℕ`) and formally proved equivalent to Conjecture 1 (`conjecture2_iff_conjecture1`), reducing unrestricted Conjecture 2 solely to **`m = 3`**. Prior merged Lean 4 proofs in `lefttosolve2/open-math-agents` (`#95512` Nov 30, `#110705`, `#239245`, `#110140`, `#16279`, `#27384` through Dec 10, 2026) also establish `m ≥ 4` and the reduction to `m = 3`.
3. **Conjecture 3 (all `k ≥ 1` — OPEN):** Verified here for `1 ≤ k ≤ 100` (`max_n = 14,696`) + unboundedness (`∀ M, ∃ n, M ≤ a n`).
4. **Conjecture 4 (general `m > 2, n ≥ 0` — OPEN):** Proved here for all `m > 2, n ≤ m(m + 3)` plus unbounded bands and positive-density APs at `m = 3, 4, 5` (see also Yi Yu `Zenodo 24803509`, Dec 3, 2026, and PR `lefttosolve2/open-math-agents#292832`, merged Dec 31, 2026).
5. **Conjecture 5 (all `m > 2`, all sufficiently large `n` — DISPROVED at `m = 33`):** Disproved in Lean 4 at `m = 33` (polygonal orders `34, 35, 36`) by `lefttosolve2/open-math-agents#15250` (Nov 28, 2026) and tracked upstream in `google-deepmind/formal-conjectures#10965` (approved Dec 23, 2026). Our formalized positive-density progressions for `m = 3, 4, 5` remain valid partial results.
6. **Standalone Classical Package (Aligned with Mathlib4 `#use-of-ai` Policy):** Published as [`ClassicalNumberTheory` `v0.2.1`](https://github.com/yongkahfai/lean-classical-number-theory) (`4,280` LF lines, `7` modules including `RegularForm123`; no direct reference to `ℝ`, `MeasureTheory`, or `FreeModule.PID`; its representation theorems still depend on real and complex analysis through Mathlib's Dirichlet theorem; Concept DOI: <https://doi.org/10.5281/zenodo.25778091>).

---

## Maintenance Template (Copy for Future Phases)

```markdown
### Phase N (`vX.Y`) — <Short Title> (<YYYY-MM-DD>)
- **Branch & Commit:** `<branch>`, `<sha>`
- **Modules:** `<file>` (`<lines>` lines) — **<new> new theorems (`<total>` total)**
- **Reconnaissance:** `<colab_jobs/...py>` → `<certificates/...json>` (`<runtime>`, `<checks>`, `<failures>`)
- **Issues & Dead Ends Hit:** ...
- **Resolutions & Discoveries:** ...
- **Headline Theorems (`[propext, Classical.choice, Quot.sound]`):** ...
- **Verification Summary:** immutability diff, `lake build`, `verify_lean.ps1`, `pytest`, privacy scan.
```
