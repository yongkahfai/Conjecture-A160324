# Formalizing OEIS A160324 Conjectures 1–5, Legendre's Three-Square Theorem, Cauchy's Polygonal Number Theorem, Dickson Regularity, and RegularForm123 in Lean 4 (`v10.1`)

# OEIS A160324 猜想 1–5、勒让德三平方和定理、柯西多边形数定理、Dickson 正则型与 `X²+2Y²+3Z²` 的 Lean 4 形式化专著（`v10.1`）

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`, ORCID: [`0009-0004-6461-3938`](https://orcid.org/0009-0004-6461-3938))  
**Date / 日期：** 2026-12-31 (text revised 2027-01-01)  
**Version / 版本：** `v10.1` (Archival Monograph, Phases 1–11 complete)  
**Repository / 代码仓库：** <https://github.com/yongkahfai/Conjecture-A160324>  
**Zenodo Concept DOI:** <https://doi.org/10.5281/zenodo.25709353>  
**Upstream Target / 上游目标：** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`)  
**Languages / 语言：** Academic English + 简体中文（逐节对照）

---

## Abstract / 摘要

**English.** We present the `v10.1` archival Lean 4 formalization (**49 proof modules, 34,436 exact LF/`wc -l` lines, 157 `#print axioms`-audited theorems**, zero `sorry`, zero `native_decide`, default `maxHeartbeats`) addressing **Conjectures 1–5** of Zhi-Wei Sun's OEIS A160324 [2] in `google-deepmind/formal-conjectures` [3], alongside from-scratch formalizations of **Gauss's Eureka theorem**, **Legendre's complete three-square theorem**, **Cauchy's polygonal number theorem** (`∀ k ≥ 3, ∀ n : ℕ`), and congruence-class representation theorems for **`2X² + 5Y² + 10Z²`** (`M % 8 = 7, M % 5 = 2`) and **`X² + 2Y² + 3Z²`** (`M % 24 = 11` and `3m₀` with odd `m₀`). Building on Phases 1–10 (`29` modules, `26,777` lines, `152` audited theorems), **Phase 11** adds 20 modules (`7,659` exact LF lines, `5` new audited theorems) formalizing the **`{5, 13}` mod-36 split-prime same-sphere walk with all four killer primes `p ∈ {7, 29, 37, 41}`** (zero square-divisor hypothesis, zero `mod 108` machinery), proving Conjecture 1 (`conjecture1_split_5_13_killers_7_29_37_41`), Conjecture 5 at `m = 3` (`conjecture5_m3_split_5_13_killers_7_29_37_41`), and Conjecture 2 at `m = 3` (`conjecture2_m3_split_5_13_killers_7_29_37_41`) over **`37,452 / 219,965 > 17 / 100` (`≈ 17.0263%` of `ℕ`, `2.15×` Phase 8)** and **`15 / 64 = 23.4375%` of coprime/prime classes `6n + 1`** (`93.75%` of the `{5, 13}` `25%` ceiling). Phase 10 previously established an **independent Lean 4 formal proof of Conjecture 2 for ALL `m ≥ 4` and ALL `n : ℕ`** (`conjecture2_all_m_ge_4`) and the formal equivalence **`conjecture2_iff_conjecture1`** (standard axioms only; `GaussEureka.lean` imports Mathlib real analysis and measure theory). Earlier phases also established `conjecture1_infinitely_many_primes` (Dirichlet `r₀ = 73 mod 2730`), the `L13` Bonferroni lower bound (`> 1.01318%`), `conjecture3_le_100`, and `r = 0` positive-density APs at `m = 4` (`1/1309²`) and `m = 5` (`1/299²`). Unrestricted Conjectures 1, 2 (order `m = 3`), 3, and 4 remain open; unrestricted Conjecture 5 was disproved in Lean 4 at `m = 33` (`lefttosolve2/open-math-agents#15250`, Nov 28, 2026; `google-deepmind/formal-conjectures#10965`, approved Dec 23, 2026), while our `m = 3, 4, 5` positive-density progressions remain valid partial results. Developed with Gemini and Google Antigravity assistance under human direction, review, and strict Lean `4.36.0` kernel verification.

**简体中文。** 本文呈现 `v10.1` 归档版 Lean 4 形式化专著（**49 个证明模块、34,436 行精确 LF/`wc -l`、157 个 `#print axioms` 审计定理**，全程零 `sorry`、零 `native_decide`、默认 `maxHeartbeats`），涵盖 `google-deepmind/formal-conjectures` [3] 中孙智伟 OEIS A160324 [2] 的**猜想 1–5**，并从零形式化**高斯尤里卡定理**、**完整勒让德三平方和定理**、**柯西多边形数定理**（`∀ k ≥ 3, ∀ n : ℕ`），以及 **`2X² + 5Y² + 10Z²`**（`M % 8 = 7, M % 5 = 2`）与 **`X² + 2Y² + 3Z²`**（`M % 24 = 11` 及奇数 `m₀` 下的 `3m₀`）在特定同余类上的表示定理。在第一至第十阶段（29 个模块，26,777 行，152 个定理）的基础上，**第十一阶段**新增 20 个模块（7,659 行精确 LF、5 个新审计定理），完成 **`{5, 13}` 模 36 分裂素数同球游走及全部四个消除素数 `p ∈ {7, 29, 37, 41}`** 的形式化（零平方因子假设、零 `mod 108`），在 **`37,452 / 219,965 > 17 / 100`（约 `17.0263%` 自然数，为第八阶段的 `2.15×`）**及 **`15 / 64 = 23.4375%` 互素/素数类 `6n + 1`**（达到 `{5, 13}` 上界 `25%` 的 `93.75%`）上证毕猜想 1、猜想 5（`m = 3`）与猜想 2（`m = 3`）。第十阶段已给出**一切 `m ≥ 4` 与一切 `n : ℕ` 上猜想 2 的独立 Lean 4 形式化证明**（`conjecture2_all_m_ge_4`）以及形式等价定理 **`conjecture2_iff_conjecture1`**（仅依赖标准公理；注 `GaussEureka.lean` 导入 Mathlib 实分析与测度论）。一般情形的猜想 1、猜想 2（`m = 3`）、猜想 3 与猜想 4 仍为开放问题；一般情形的猜想 5 已于 `m = 33` 处被 Lean 4 证伪（`lefttosolve2/open-math-agents#15250`，2026 年 11 月 28 日；`google-deepmind/formal-conjectures#10965`，2026 年 12 月 23 日批准），本文在 `m = 3, 4, 5` 上的正密度结果仍然有效。本工作在人工架构、审查与 Lean `4.36.0` 内核严格检验下，借助 Gemini 与 Google Antigravity 辅助完成。

---

## 1. Introduction, Problem Statement & Scope / 引言、精确问题描述与证明边界

For $k \ge 3$ and $x \in \mathbb{N}$, `FormalConjectures/OEIS/160324.lean` [3] defines:

```lean
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

def pentagonal (y : ℕ) : ℕ := polygonalNumber 5 y
def hexagonal  (z : ℕ) : ℕ := polygonalNumber 6 z

def a (n : ℕ) : ℕ :=
  let max_coord_bound := n.sqrt + 2
  ∑ x ∈ Finset.range max_coord_bound,
    ∑ y ∈ Finset.range max_coord_bound,
      ∑ z ∈ Finset.range max_coord_bound,
        if x ^ 2 + pentagonal y + hexagonal z = n then 1 else 0
```

Writing $T_x = \mathrm{tri}(x) = x(x-1)/2$, Zhi-Wei Sun's conjectures (2009; OEIS A160324 [2]; see also Sun's 2009 paper `arXiv:0905.0635` [11], which already proved the $m = 3$ case when negative/generalized indices are allowed) ask whether:
- **Conjecture 1 (`conjecture1`, April 2009):** $\forall n \in \mathbb{N},\; 0 < a(n)$ (equivalently, $n = x^2 + p_5(y) + p_6(z)$).
- **Conjecture 2 (`conjecture2`, Aug 15 2009):** $\forall m > 2,\; \forall n \in \mathbb{N},\; \exists x : \mathrm{Fin}\,m \to \mathbb{N},\; n = \sum_{i=0}^{m-1} p_{m+i+1}(x_i)$.
- **Conjecture 3 (`conjecture3`, Sep 04 2009):** $\forall k \in \mathbb{N},\; 0 < k \implies \exists n \in \mathbb{N},\; a(n) = k$ (the sequence $a$ contains every positive integer).
- **Conjecture 4 (`conjecture4`, Aug 21 2009):** $\forall m > 2,\; \forall n \in \mathbb{N},\; \exists x_1, x_2, x_3, r \in \mathbb{N},\; r \le m-3 \land n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r$.
- **Conjecture 5 (`conjecture5`, Aug 21 2009):** $\forall m > 2,\; \forall^{\infty} n \text{ in } \mathrm{Filter.atTop},\; \exists x_1, x_2, x_3 \in \mathbb{N},\; n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3)$ *(disproved in Lean 4 at $m = 33$ by `lefttosolve2/open-math-agents#15250` [12], Nov 28, 2026; upstream `google-deepmind/formal-conjectures#10965`, approved Dec 23, 2026)*.

**简体中文。** `FormalConjectures/OEIS/160324.lean` [3] 定义了 0 起始的 $k$ 边形数 $p_k(x)=(k-2)T_x+x$（其中 $T_x=x(x-1)/2$）以及表示数序列 $a(n)$。孙智伟（2009，OEIS A160324 [2]；另见 `arXiv:0905.0635` [11]，其中已证毕允许负指标/广义指标时的 $m=3$ 情形）提出全部五个猜想：猜想 1 断言对一切 $n\in\mathbb{N}$ 有 $0 < a(n)$；猜想 2 断言对一切 $m>2, n\in\mathbb{N}$ 有 $n=\sum_{i=0}^{m-1}p_{m+i+1}(x_i)$；猜想 3 断言每个正整数 $k>0$ 都会作为 $a(n)$ 出现；猜想 4 断言存在 $r\le m-3$ 使 $n=p_{m+1}(x_1)+p_{m+2}(x_2)+p_{m+3}(x_3)+r$；猜想 5 断言对每个 $m>2$，一切充分大的 $n$ 均可零余数地表示为 $p_{m+1}(x_1)+p_{m+2}(x_2)+p_{m+3}(x_3)$（已于 $m=33$ 处被 Lean 4 证伪，见 `lefttosolve2/open-math-agents#15250` [12] 与 `formal-conjectures#10965`）。注意到当 $m=3$ 时 $r\le 0$，因此 `Conjecture4At 3 n`、`Conjecture5At 3 n` 与猜想 1 完全等价。

> **Scope Boundary / 证明边界声明 (`v10.1`)**
> - **Formally proved (49 proof modules, 34,436 lines exact LF/`wc -l`, 157 audited theorems, zero `sorry`, zero `native_decide`, default `maxHeartbeats`):**
>   - **Note on `Challenge.lean`:** The `sorry` stubs in `Challenge.lean` are intentional statement-only interfaces for Palomar `lake comparator` (**18 declarations**); all 49 modules under `proofs/` and `Solution.lean` are 100% `sorry`-free.
>   - **From-Scratch Classical Formalizations:** Gauss's Eureka theorem, Legendre's complete three-square theorem (`legendre_sum_three_squares_iff`, Ankeny 1957 [1]), Cauchy's polygonal number theorem (`cauchy_polygonal_number_theorem`, $\forall k \ge 3,\; \forall n \in \mathbb{N}$, Nathanson 1987 [10]), and congruence-class representation theorems for $2X^2 + 5Y^2 + 10Z^2$ (`dickson_2_5_10_of_mod_40`, $M \equiv 7\pmod 8, M \equiv 2\pmod 5$, Dickson 1939 [8]) and $X^2 + 2Y^2 + 3Z^2$ (`regular_1_2_3_of_mod_24`, $M \equiv 11\pmod{24}$, plus `regular_1_2_3_of_three_mul_odd`, $3m_0$ for odd $m_0$). Standalone PR snapshots: `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines) and `artifacts/CauchyPolygonal_MathlibPR.lean` (`2,258` lines).
>   - **`conjecture1` ($m=3$, `0 < a n`):** **`{5, 13}` mod-36 split-prime same-sphere walk with killers `{7, 29, 37, 41}`** (`conjecture1_split_5_13_killers_7_29_37_41`: `37,452 / 219,965 > 17 / 100 ≈ 17.0263%` of `ℕ`, `15 / 64 = 23.4375%` of coprime/prime classes `6n + 1`, zero square-divisor hypothesis, zero `mod 108`), `{5, 7, 13}` walk (`36 / 455 ≈ 7.912%`, `12.5%` of primes `6n + 1`), **`conjecture1_infinitely_many_primes`** (Dirichlet `r₀ = 73 mod 2730`), and the 13-modulus square-divisor union `L13` (`≈ 1.01318% > 1/100`).
>   - **`conjecture2`:** **independent Lean 4 formal proof for ALL `m ≥ 4` and ALL `n : ℕ`** (`conjecture2_all_m_ge_4`, uniting `conjecture2_m4_all_nat` and `conjecture2_all_m_ge_5`) and formal equivalence **`conjecture2_iff_conjecture1`** (standard axioms only; note `GaussEureka.lean` imports Mathlib real analysis and measure theory); prior cubic/quintic/tower bounds remain audited in `proofs/`.
>   - **`conjecture3` (`∃ n, a n = k`):** pure-kernel **`conjecture3_le_100`** ($1 \le k \le 100$, $\max n = 14{,}696$, using certified-root evaluator `checkAllCert` for `31 ≤ k ≤ 100` atop `aFast` for `k ≤ 30`) and pigeonhole **`conjecture3_a_unbounded`** ($\forall M,\; \exists n,\; M \le a(n)$).
>   - **`conjecture4`:** unconditional for all $m > 2,\; n \le m(m+3)$ (`conjecture4_beyond_quadratic_v4`), explicit unbounded bands ($n \to \infty$), forced square divisors (`m ≥ d² + 2`), and positive-density APs at $m = 3, 4, 5$.
>   - **`conjecture5` ($r = 0$):** **`conjecture5_m3_split_5_13_killers_7_29_37_41`** (`37,452 / 219,965 ≈ 17.0263%` of `ℕ`, `15 / 64 = 23.4375%` of coprime/prime `6n + 1` at `m = 3`), `conjecture5_m3_split_5_7_13` (`36/455 ≈ 7.912%` at `m = 3`), positive-density APs for **all three consecutive orders** $m = 3$ (`> 1.013%`), **`m = 4`** (`1713481k + 671113`, density `1/1309²`), and **`m = 5`** (`89401k + 61090`, density `1/299²`), plus infinite diagonal families, the non-diagonal $m = 4$ family `conjecture5_m4_nondiagonal_family`, the infinite Pell sphere identity `pell_orthogonal_sphere_identity`, and the $m = 7$ sphere bijection.
> - **Not claimed / 尚未解决或已证伪的部分:** Unrestricted `conjecture1` ($m = 3$), unrestricted `conjecture2` (order **`m = 3`**), unrestricted `conjecture3` (all $k > 100$), and unrestricted `conjecture4` ($n > m(m+3)$) remain **open research problems**. Unrestricted **`conjecture5`** was **disproved in Lean 4 at `m = 33`** (polygonal orders `34, 35, 36`) by `lefttosolve2/open-math-agents#15250` [12] (merged Nov 28, 2026) and tracked upstream in `google-deepmind/formal-conjectures#10965` (approved Dec 23, 2026); our `m = 3, 4, 5` positive-density progressions remain valid partial results.

---

## 2. Algebraic Reductions, Base Cases & `conjecture2` Reduction / 代数约简与基础情形

**Source:** `proofs/OeisA160324_Target1.lean` (`355` lines, byte-identical to `main`)

- **`three_polygonal_decomp`:** $p_{m+1}(x_1)+p_{m+2}(x_2)+p_{m+3}(x_3) = (m-1)(T_{x_1}+T_{x_2}+T_{x_3}) + (T_{x_2}+2T_{x_3}) + (x_1+x_2+x_3)$ in $\mathbb{N}$.
- **`completing_the_square_int` & `weighted_three_squares_int`:** $8(k-2)p_k(x)+(k-4)^2 = (2(k-2)x-(k-4))^2$, giving $8abc(n-r)+C_m = bc\,u_1^2 + ac\,u_2^2 + ab\,u_3^2$ for $(a,b,c)=(m-1,m,m+1)$.
- **`overlap_covers_interval`, `overlap_covers_all_residues`, `conjecture4_le_two_mul`:** sharp bound $n \le 2m$ for ordered triples, plus pure kernel `decide` lookup tables `conjecture4_m3_le_40` and `conjecture4_m4_le_40` (`[propext]`).
- **`conjecture2At_of_conjecture4At`:** places $r$ trailing `1`s and $m-3-r$ trailing `0`s among $p_{m+4},\dots,p_{2m}$.

**简体中文。** `Target1`（355 行，相对 `main` 零改动）建立三项多边形数和分解、整数配方与三元加权平方和恒等式（含常数项 $C_m$）、余数窗口覆盖引理、锐利线性界 $n\le 2m$、仅依赖 `[propext]` 的 $m\in\{3,4\}, n\le 40$ 内核 `decide` 证书及 `conjecture4` → `conjecture2` 推论。

---

## 3. From-Scratch Proof of Gauss's Eureka Theorem / 高斯尤里卡定理从零形式化

**Source:** `proofs/GaussEureka.lean` (`1,010` lines, byte-identical to `main`)

Following Ankeny (1957) [1], five stages establish `gauss_eureka` (absent from Mathlib4 [4]): (1) `unimodular_two_exists_orthonormal` (strong induction reduces positive-definite symmetric $B \in M_2(\mathbb{Z}), \det B = 1$ to $I_2$); (2) `unimodular_three_exists_unit` (Minkowski convex body theorem on $B(0,r) \subset \mathbb{R}^3$, $\frac{4}{3}\pi r^3 > 8$); (3) `unimodular_three_represents_sq` (PID orthogonal complement splitting over $\mathbb{Z}$); (4) `sum_three_squares_of_mod_eight_eq_three_squarefree` (CRT + Dirichlet primes in AP + Jacobi reciprocity); and (5) `sum_three_squares_of_mod_eight_eq_three` & `gauss_eureka` (odd prime square-factor descent and $N = 8Q+3$).

**简体中文。** `GaussEureka.lean`（1,010 行，相对 `main` 零改动）按 Ankeny（1957）[1] 分五步从零完成形式化：二维幺模二次型约化、三维欧氏球闵可夫斯基凸体定理、PID 正交分裂、CRT+狄利克雷素数定理+雅可比互反律构造 Gram 矩阵，以及奇素数平方因子下降至 $N=8Q+3$。

---

## 4. Complete Quadratic Regime ($n \le m(m+1)$) / 完整二次区间的证明

**Source:** `proofs/OeisA160324_Quadratic.lean` (`641` lines, byte-identical to `main`)

Canonical Eureka triples (`gauss_eureka_canonical`: $a \ge b \ge c$, $a,b,c \ne 1$) with $z := \mathrm{zCount}(a,b,c)$ define $\mathrm{Bmin}_m(a,b,c) = (m-1)Q + (T_b+2T_c) + S$ and $\mathrm{Bmax}_m(a,b,c) = (m-1)Q + (T_b+2T_a) + S + z$. Phase 2 proves 4-permutation stitching (`canonical_covers_of_spread_le`, $T_a-T_c \le m-2$), the unbounded cross-level overlap theorem (`eureka_step_overlap`, all $Q \ge 3$), and the base bridge $[0, 3m+3]$, yielding `conjecture4_quadratic` and `conjecture2_quadratic` for all $m > 2, n \le m(m+1)$.

**简体中文。** 结合规范尤里卡三元组、4 置换拼接、无界跨层级重叠不等式 `eureka_step_overlap` 与 $[0,3m+3]$ 桥接引理，闭合了全部 $m>2, n\le m(m+1)$ 的二次区间证明。

---

## 5. Phase 3: 6-Perm Covering, Beyond-Quadratic `conjecture4`, & Cubic `conjecture2` / 第三阶段结果

**Source:** `proofs/OeisA160324_SuperQuadratic.lean` (`1,115` lines, byte-identical to `main`)

- **`canonical_covers_of_six_perm`:** for $d_1 = T_a - T_b$, $d_2 = T_b - T_c$, if $2\min(d_1,d_2) \le m-2$ and $|d_1-d_2| \le m-2$, all 6 permutations with `zCount` zero-flips cover $[\mathrm{Bmin}_m, \mathrm{Bmax}_m+(m-3)]$.
- **`tri_split_mod3` & `gauss_eureka_nonskew`:** exact mod-3 triangular splitting yields non-skew canonical triples for every $Q \ge 4$, proving **`conjecture4_beyond_quadratic`** ($\forall m > 2,\; n \le m(m+2)$).
- **`eureka_step_overlap_tight` & `conjecture2_cubic`:** tight overlap ($r \le m-4$ on $[2m+3, m(m-1)]$) yields **`conjecture2_cubic`** ($\forall m \ge 12,\; n \le \lfloor m^3/4 \rfloor$).
- **Unbounded ($n \to \infty$) families:** diagonal bands $[3mT_k+3k, 3mT_k+3k+(m-3)]$ plus three exact zero-remainder $m=3$ quadratic families ($9k^2+1$, $3k^2-k$, $9T_k+3k$).

**简体中文。** 第三阶段（1,115 行，相对 `main` 零改动）证明精确 6 置换覆盖判据、模 3 三角数分裂与非偏斜规范三元组、`conjecture4_beyond_quadratic`（$n\le m(m+2)$）、收紧重叠与三次界 `conjecture2_cubic`（$\forall m\ge 12, n\le \lfloor m^3/4\rfloor$），以及显式无界带与三个 $m=3$ 二次无穷族。

---

## 6. Phase 4: Square-Divisor Rotations, `conjecture1` Positive Density, & Degree Tower / 第四阶段结果

**Source:** `proofs/OeisA160324_SquareDivisors.lean` (`1,959` lines, byte-identical to `main`)

- **`m3_orthogonal_sphere_int`, `m3_of_orthogonal_cone`, & `sum_three_squares_of_two_mul_odd`:** exact $1/8$-sphere bijection $s^2+t^2+u^2 = 2(6n+1)$ and from-scratch Ankeny even-sphere theorem ($2M$ for all odd $M$).
- **Positive-density progressions (`d = 49, 35`):** `conjecture4_m3_pos_density_49` ($2401k+400$, 22 matrices, 0-split) and `conjecture4_m3_pos_density_35` ($1225k+204$, $19+17$ matrices, 2-way split), bridged directly to Sun's `conjecture1` (`conjecture1_pos_density_49`, `conjecture1_pos_density_35`, combined union density `73/60025 ≈ 0.1216%`).
- **`exists_remainder_dvd_sq`:** for odd $d$ coprime to $(m-1)m(m+1)$ and $m \ge d^2+2$, some $r \le m-3$ forces $d^2 \mid 8(m-1)m(m+1)(n-r)+C_m$.
- **Polygonal buffer-squaring engine:** `conjecture2_buffer_extend`, **`conjecture2_quintic`** ($\forall m \ge 40, n \le \lfloor m^5/32\rfloor$), and **`conjecture2_degree_tower`** ($m \ge \max(128, 16(4t+10)^2),\; n \le 32m\lfloor m/64\rfloor^{2^t}$), attaining quasi-exponential height $\exp(\Omega(\sqrt{m}\log m))$.

**简体中文。** 第四阶段（1,959 行，相对 `main` 零改动）建立 $m=3$ 正交八分球面双射与偶球面 Ankeny 定理，证毕 $d=49,35$ 两条正密度等差数列并直接桥接至猜想 1（并集密度约 `0.1216%`），证明一般 $m\ge d^2+2$ 的强迫平方因子引理 `exists_remainder_dvd_sq`，并构建缓冲平方引擎证毕五次界与超多项式倍次塔 `conjecture2_degree_tower`。

---

## 7. Phase 5 (`v4.0`): Complete Legendre Theorem, Multi-Layer Bounds, `0.347%` Density, & CI / 第五阶段结果

**Sources:** `proofs/LegendreThreeSquares.lean` (`351` lines) & `proofs/OeisA160324_MultiLayer.lean` (`1,657` lines); standalone PR snapshot `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines; packaged in `ClassicalNumberTheory` [9])

### 7.1 Complete Legendre Three-Square Theorem & Standalone PR Snapshot / 完整勒让德三平方和定理

- **`sum_three_squares_of_mod_eight_eq_one_or_five`:** For $N \equiv 1,5 \pmod 8$ ($N = 1$ via $(1,0,0)$; for $N \ge 5$), CRT + Dirichlet's theorem select a prime $q > N$ with $q \equiv 1 \pmod 4$ (if $N \equiv 1 \pmod 8$) or $q \equiv 3 \pmod 4$ (if $N \equiv 5 \pmod 8$) and $2q \equiv -1 \pmod N$. Jacobi reciprocity yields $(-N/q) = 1$, constructing the **direct symmetric unimodular Gram matrix**
  $$A = \begin{pmatrix} N & 0 & 1 \\ 0 & 2q & b \\ 1 & b & c \end{pmatrix}, \qquad c = \frac{Nb^2 + 2q + 1}{2qN}, \qquad \det A = 1,$$
  with **no prime-square descent needed**, and `GaussEureka.unimodular_three_represents_sq` concludes immediately.
- **`not_sum_three_squares_of_four_pow_mul_eight_add_seven`:** Mod-8 square residues exclude $8b+7$, and 2-adic descent on $x^2+y^2+z^2 \equiv 0 \pmod 4$ extends necessity to all $4^a(8b+7)$.
- **`legendre_sum_three_squares_int_iff` & `legendre_sum_three_squares_iff`:** Combining all three congruence classes ($N \equiv 3 \pmod 8$ from `GaussEureka`, $2M$ for odd $M$ from `SquareDivisors`, and $N \equiv 1,5 \pmod 8$ from `LegendreThreeSquares`) plus 4-power factoring gives the full biconditional:
  $$(\exists x,y,z \in \mathbb{N},\; N = x^2 + y^2 + z^2) \iff \forall a, b \in \mathbb{N},\; N \ne 4^a(8b + 7).$$
- **Standalone PR Snapshot (`artifacts/SumThreeSquares_MathlibPR.lean`, `1,564` lines; packaged in `ClassicalNumberTheory` [9]):** Extracts the complete Ankeny proof (`unimodular_two_exists_orthonormal`, `unimodular_three_represents_sq`, all three classes, full Legendre iff, and `gauss_eureka`) into a single self-contained file outside `lakefile.toml` with zero warnings under `-DwarningAsError=true` and standard axioms only.

**简体中文。** `LegendreThreeSquares.lean`（351 行）直接构造三阶对称幺模 Gram 矩阵（无需素数平方下降）证毕最后剩余同余类 $N\equiv 1,5\pmod 8$，结合 2-进下降证毕 $4^a(8b+7)$ 必要性，完整闭合勒让德三平方和定理 `legendre_sum_three_squares_iff`。全部基础与定理已剥离至独立自包含的快照文件 `artifacts/SumThreeSquares_MathlibPR.lean`（1,564 行，已收入 `ClassicalNumberTheory` [9]，不加入 `lakefile.toml`），在 `-DwarningAsError=true` 下零警告通过且仅依赖标准公理。

### 7.2 `R₃` Orthogonal Balancing & Multi-Layer `conjecture4` (`n ≤ m * (m + 3)`) / 正交平衡与多层推进

- **`rot3_tri_balance`:** For any canonical triple $(a,b,c)$ with $Q = T_a+T_b+T_c \not\equiv 2 \pmod 3$, a finite 27-case `Fin 3` `decide` check finds signs $\varepsilon_2,\varepsilon_3 \in \{\pm 1\}$ such that the orthogonal similarity $R_3 = \frac{1}{3}\bigl(\begin{smallmatrix}2&2&-1\\2&-1&2\\-1&2&2\end{smallmatrix}\bigr)$ maps $(2a-1, \varepsilon_2(2b-1), \varepsilon_3(2c-1))$ to an exact odd integer triple yielding another canonical representation of $Q$.
- **`skew_layer_bridged_by_neighbors`:** Multi-$Q$ bridge showing that overlapping non-skew layers $Q-1$ and $Q+1$ cover an intermediate skew-only layer $Q$ with zero gaps.
- **`conjecture4_beyond_quadratic_v4`:** Proves **`∀ m > 2, ∀ n ≤ m * (m + 3), Conjecture4At m n`**. For $m \ge 8$ and $Q = m+2$, the sole internal gap occurs when $m = T_a$ and $(a,2,2)$ leaves a single missing integer between $m^2+2m+a+2$ and $m^2+2m+a+4$; the exact **zero-remainder hole plug**
  $$p_{m+1}(a) + p_{m+2}(3) + p_{m+3}(0) = m^2 + 2m + a + 3$$
  closes it cleanly for all $a \ge 3$ (`hole_plug_tri_m`), while `canonical_covers_m_add_one`, `canonical_covers_m_add_two_ext`, and `canonical_covers_m_add_three` complete the layers within default `maxHeartbeats`.

**简体中文。** `rot3_tri_balance` 利用 $R_3$ 正交反射旋转在一切 $Q\not\equiv 2\pmod 3$ 上构造新规范见证；`skew_layer_bridged_by_neighbors` 形式化相邻非偏斜层桥接偏斜层的机制。针对 $m=T_a, Q=m+2$ 处的唯一孤立缺口，单点零余数见证 $p_{m+1}(a)+p_{m+2}(3)+p_{m+3}(0)=m^2+2m+a+3$ 将其精确闭合，最终在默认 `maxHeartbeats` 下无条件证毕 **`conjecture4_beyond_quadratic_v4`**（$\forall m>2, n\le m(m+3)$）。

### 7.3 Sharpened `conjecture2` Cubic & Super-Polynomial Tower Bounds / 锐化猜想 2 边界

- **`conjecture2_cubic_sharpened`:** **$\forall m \ge 14,\; \forall n \le m^3,\; \mathrm{Conjecture2At}\,m\,n$** — **4× sharper** than `v3.1`'s $\lfloor m^3/4\rfloor$, proved by applying `conjecture2_buffer_extend` twice on `conjecture4_slack2_interval` ($m \in [16,39]$ with $X_1 = m-9, X_2 = 2m-10$, plus explicit pairs for $m=14,15$ and `conjecture2_quintic` for $m \ge 40$).
- **`conjecture2_degree_tower_sharpened`:** Replacing `v3.1`'s $2m$ step factor with $9m/8$ sharpens the tower base from $m/64$ to $m/8$:
  $$\forall t, m, n \in \mathbb{N},\quad m \ge \max(128, 16(4t+10)^2) \land n \le 4m\lfloor m/8\rfloor^{2^t} \implies \mathrm{Conjecture2At}\,m\,n,$$
  an **$8^{2^t - 1}\times$ gain** at every level $t \ge 1$ (e.g., $\approx 3.28 \times 10^4\times$ at $t=2$, $\approx 1.80 \times 10^{13}\times$ at $t=4$).

**简体中文。** 两步缓冲平方将三次界无条件锐化 4 倍至 `conjecture2_cubic_sharpened`（$\forall m\ge 14, n\le m^3$）；将步长系数由 $2m$ 压紧至 $9m/8$ 后，`conjecture2_degree_tower_sharpened` 将底数从 $m/64$ 提升至 $m/8$（每层 $t\ge 1$ 增益达 $8^{2^t-1}$ 倍）。

### 7.4 Generic `Mod12Mat` Cover Engine & `0.34733%` Union Density for `conjecture1` / 泛型旋转引擎与 `0.34733%` 正密度

Parameterizing the Weyl-chamber rotation checker into public theorems `conjecture{1,4}_of_rotation_cover_{0,2}split` lets pure kernel `decide` certify four new compact moduli (`≤ 23` matrices per sub-cone, default `maxHeartbeats`):

| Modulus $d$ | Progression $d^2 k + r$ | Split | Sub-cone Matrices | Single Density | `0 < a` Theorem |
| ---: | :--- | :---: | :---: | ---: | :--- |
| 49 (`v3.1`) | $2401k + 400$ | 0-split | `22` | `0.04165%` | `conjecture1_pos_density_49` |
| 35 (`v3.1`) | $1225k + 204$ | 2-split | `19 + 17` | `0.08163%` | `conjecture1_pos_density_35` |
| 31 (`v4.0`) | $961k + 160$ | 2-split | `23 + 23` | `0.10406%` | `conjecture1_pos_density_31` |
| 43 (`v4.0`) | $1849k + 308$ | 2-split | `23 + 20` | `0.05408%` | `conjecture1_pos_density_43` |
| 53 (`v4.0`) | $2809k + 468$ | 2-split | `19 + 17` | `0.03560%` | `conjecture1_pos_density_53` |
| 55 (`v4.0`) | $3025k + 504$ | 0-split | `22` | `0.03306%` | `conjecture1_pos_density_55` |

**`conjecture1_of_dvd_union_phase5`** shows that any $n \in \mathbb{N}$ with $d^2 \mid 6n+1$ for some $d \in [49, 35, 31, 43, 53, 55]$ satisfies $0 < a(n)$. **`conjecture1_union_density_gt_quarter_percent`** kernel-proves the exact inclusion-exclusion density in $\mathbb{Q}$:
$$\mathrm{exactUnionDensityQ}\,[49,35,31,43,53,55] = \frac{65409522221}{18832103971373} \approx 0.34733\% > \frac{1}{400}\;(0.25\%),$$
nearly **3×** `v3.1`'s `73/60025 ≈ 0.12162%`.

**简体中文。** 泛型 `Mod12Mat` 旋转覆盖引擎在默认 `maxHeartbeats` 下用纯内核 `decide` 一次证毕 $d\in\{31,43,53,55\}$ 四条新等差数列（每个子锥不超过 23 个矩阵），与 `v3.1` 的 $\{49,35\}$ 合并导出 `conjecture1_of_dvd_union_phase5` 与精确有理容斥密度定理 `conjecture1_union_density_gt_quarter_percent`：**`65409522221 / 18832103971373 ≈ 0.34733% > 1/400`**（近 `v3.1` 的 3 倍）。

### 7.5 Automated GitHub Actions CI / 自动化持续集成

`.github/workflows/lean_ci.yml` automates on every push and PR (with job-level `shell: bash` and `set -euo pipefail` in every bash step, including the piped `#print axioms` audit): (1) comment-stripped forbidden-token audit across all 49 proof modules (`34,436` lines) plus both standalone PR snapshots (`artifacts/SumThreeSquares_MathlibPR.lean` and `artifacts/CauchyPolygonal_MathlibPR.lean`); (2) `lake build` across all 49 proof libraries (with per-lib `-DwarningAsError=true` in `lakefile.toml`), `Challenge`, and `Solution`; (3) standalone `lake env lean -DwarningAsError=true` checks on both standalone PR snapshots; (4) exact 157-theorem `#print axioms` audit rejecting `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler`; and (5) `pytest -v scripts/verify_witnesses.py` (`12 passed`).

**简体中文。** `.github/workflows/lean_ci.yml`（全任务 `shell: bash` 且每个步骤均启用 `set -euo pipefail`，含管道 `#print axioms` 审计）自动执行禁用词审计（全部 49 个证明模块、34,436 行及两份独立快照文件）、全部 49 个证明库（`-DwarningAsError=true`）与 `Challenge`/`Solution` 构建、两份独立快照文件严格校验、精确 157 条定理公理审查以及 Python 证书测试（`12 passed`）。

---

## 8. Phase 6 (`v5.0`): Fermat–Cauchy Polygonal Number Theorem, `conjecture3`/`5`, 3D Clifford/Cayley Engine & `m = 5` Sphere Bijection / 第六阶段结果

**Sources:** `proofs/CauchyPolygonal.lean` (`683` lines) & `proofs/OeisA160324_EllipsoidAndC3.lean` (`761` lines); standalone PR snapshot `artifacts/CauchyPolygonal_MathlibPR.lean` (`2,258` lines; packaged in `ClassicalNumberTheory` [9]).

### 8.1 Full Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`)

Using `GaussEureka.gauss_eureka` (`k = 3`, `cauchy_triangular`), `Nat.sum_four_squares` (`k = 4`, `cauchy_square`), and a Nathanson (1987) [10] lemma with integer bounds (`nathanson_cauchy_lemma`, resting on the three-square theorem for `N ≡ 3 mod 8`) avoiding `r = m - 1` via two consecutive odd `B` candidates (`cauchy_strong_large`, `n ≥ 141m`) stitched with a 6-chunk 291-node pure-kernel `decide` chain (`cauchy_strong_small`, `n ≤ 145m`), we prove **`cauchy_polygonal_strong`** (`∀ k ≥ 5, ∀ n`) and **`cauchy_polygonal_number_theorem`** (`∀ k ≥ 3, ∀ n`). Standalone **`artifacts/CauchyPolygonal_MathlibPR.lean`** (`2,258` lines, outside `lakefile.toml`) bundles Legendre + Eureka + Cauchy Polygonal with `-DwarningAsError=true` and strictly standard axioms.

**简体中文。** 结合高斯尤里卡定理（`k=3`）、四平方和定理（`k=4`）、采用整数界的 Nathanson（1987）[10] 引理（以 `N ≡ 3 mod 8` 情形的三平方和定理为基础；`n ≥ 141m` 双奇候选 `B` 避开 `r = m - 1`）与 6 分块 291 节点纯内核 `decide` 链（`n ≤ 145m`），无条件证毕完整费马–柯西多边形数定理 **`cauchy_polygonal_number_theorem`**，并导出独立快照 **`artifacts/CauchyPolygonal_MathlibPR.lean`（2,258 行，已收入 `ClassicalNumberTheory` [9]）**。

### 8.2 Complete Upstream `conjecture3` & `conjecture5` Coverage

- **`conjecture3` (`∃ n, a n = k`):** structurally recursive binary-search evaluator `aFast` (`existsSqBin`, exact equivalence `a_eq_aFast` for all `n, b, fuel` with `n.sqrt + 2 ≤ b ∧ b < 2^fuel`) powers pure-kernel **`conjecture3_le_30`** (`1 ≤ k ≤ 30`, `max_n = 1,046`) under default `maxHeartbeats`, paired with pigeonhole **`conjecture3_a_unbounded`** (`∀ M, ∃ n, M ≤ a n`).
- **`conjecture5` (`r = 0`):** `Conjecture5At`, **`conjecture5_m3_of_dvd_union_phase5`** (`0.34733%` positive density at `m = 3`), `conjecture5_infinite_diagonal`, and `conjecture5_unbounded`.

### 8.3 Corrected 3D Clifford/Cayley Automorph Engine (`m ≥ 4`) & `m = 5` Sphere Bijection

- **Exact sign-corrected identity (`cayley_ellipsoid_norm_eq`):** `Rᵀ diag(d₁, d₂, d₃) R = Δ² diag(d₁, d₂, d₃)` identically over `ℤ` for `Δ = w² + d₂d₃p² + d₁d₃q² + d₁d₂s²`.
- **`m = 4` reduced ellipsoid:** `5u₁² + 15v₂² + 3u₃² = 120(n - r) + 47` (`m4_reduced_ellipsoid_int`, `m4_of_reduced_ellipsoid`), `d = 61` lift `conjecture5_m4_cayley_lift`, and the first unconditional infinite strictly non-diagonal `r = 0` family **`conjecture5_m4_nondiagonal_family`**: `61² * ((27k² + 33k + 10)/2) + 1457 = p₅(99k+36) + p₆(61k+46) + p₇(106k+75)` for all `k ∈ ℕ` (caught & verified exactly by the Lean 4 kernel!).
- **`m = 5` exact orthogonal octant sphere bijection:** `S² + T² + U² = 60(n - r) + 41` (`m5_orthogonal_sphere_int`, `m5_of_orthogonal_cone`, `m5_sphere_exists` seeded by `LegendreThreeSquares`), and explicit `d = 11` lift **`conjecture5_m5_euler_lift`** (`17S + 46T - 35U + 15`, `25S - 10T - U + 9`, `6S + 13T + 20U + 10`).

---

## 9. Phase 7 (`v6.0`): `> 1.013%` Density, `m = 4, 5` Positive Density, Dickson Regularity, & Complete `conjecture2` at `m = 5` / 第七阶段结果

**Sources:** `OeisA160324_OnePercentDensity.lean` (`2,390` lines), `OeisA160324_M5PositiveDensity.lean` (`815` lines), `DicksonRegular2510.lean` (`1,111` lines), `OeisA160324_M4PositiveDensity.lean` (`646` lines), and `OeisA160324_Conjecture2M5Complete.lean` (`1,422` lines).

### 9.1 `> 1.013%` Positive Density for `conjecture1` (`L13`) & `conjecture3_le_100` / 猜想 1 超 1% 正密度与 `conjecture3_le_100`

**English.** Extending the Weyl-chamber rotation checker to `4tri`, `8tri`, and `16tri` linear sub-cones adds seven compact moduli to Phase 5's six moduli (`[31, 35, 43, 49, 53, 55]`), forming the 13-modulus union `L13 = [23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59]`:

| Modulus $d$ | Progression $d^2 k + r$ | Split | Sub-cone Matrices | Total |
| ---: | :--- | :---: | :--- | ---: |
| 23 | $529k + 88$ | `16tri` | `19,16,18,16,18,21,16,21,19,16,16,16,18,16,22,20` | 288 |
| 25 | $625k + 104$ | `8tri` | `19,19,20,22,18,17,17,16` | 148 |
| 29 | $841k + 140$ | `8tri` | `23,19,16,16,18,19,19,17` | 147 |
| 37 | $1369k + 228$ | `4tri` | `19,21,21,16` | 77 |
| 41 | $1681k + 280$ | `4tri` | `19,18,16,20` | 73 |
| 47 | $2209k + 368$ | `2split` | `21,22` | 43 |
| 59 | $3481k + 580$ | `4tri` | `18,16,16,16` | 66 |

We prove **`conjecture1_of_dvd_union_one_percent`** and **`conjecture5_m3_of_dvd_union_one_percent`** for `L13`, and certify its **zero-recursion 2-term Bonferroni lower bound** (pure structural `List` recursion with zero `termination_by`):
$$\mathrm{bonf2Q}\,L_{13} = \frac{72290141312904807192119691025506439}{7134970047771531913411136891581680625} \approx 1.01318\% > \frac{1}{100}$$
(`conjecture1_bonf2_gt_one_percent`). Chunked pure-kernel `decide` verification using the primitive `Nat.ble`/`Nat.beq` certified-root evaluator `checkAllCert` for `31 ≤ k ≤ 100` (building on `aFast` for `k ≤ 30`) proves **`conjecture3_le_100`** ($\forall k \in [1, 100],\; \exists n,\; a(n) = k$, $\max n = 14{,}696$).

**简体中文。** 将 Weyl 腔体旋转覆盖器扩展至 `4tri`、`8tri` 与 `16tri` 线性子锥后，在第五阶段 6 个模数基础上新增 7 个模数构成 13 模并集 `L13 = [23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59]`，证毕 `conjecture1_of_dvd_union_one_percent` 与 `conjecture5_m3_of_dvd_union_one_percent`。利用纯结构列表递归（零 `termination_by`）的二阶 Bonferroni 下界 `bonf2Q` 在内核中精确证毕 `conjecture1_bonf2_gt_one_percent`（`≈ 1.01318% > 1/100`）；`31 ≤ k ≤ 100` 使用原始 `Nat.ble`/`Nat.beq` 认证根求值器 `checkAllCert`（承接 `k ≤ 30` 的 `aFast`），将猜想 3 验证推进至 `conjecture3_le_100`（`max_n = 14,696`）。

### 9.2 Unconditional `r = 0` Positive Density at `m = 5` (`d = 299`) / `m = 5` 零余数正密度

**English.** Building on `m5_orthogonal_sphere_int` and `m5_sphere_exists` (`S² + T² + U² = 60n + 41`, seeded by `LegendreThreeSquares`), `OeisA160324_M5PositiveDensity.lean` (`815` lines) certifies a `4tri` Euler quaternion rotation cover at `d = 299` (`[97, 98, 97, 96]` = `388` matrices) partitioned into `20` `(S % 5, S % 4)` chunks via pure-kernel `decide +kernel`, proving **`conjecture5_m5_pos_density_299`**: `∀ k : ℕ, Conjecture5At 5 (89401 * k + 61090)` (density `1/299²`), along with corollaries `conjecture4_m5_pos_density_299` and `conjecture2_m5_pos_density_299`.

**简体中文。** 在 `m = 5` 正交球面双射 `S² + T² + U² = 60n + 41`（由 `LegendreThreeSquares` 提供种子）之上，`OeisA160324_M5PositiveDensity.lean`（815 行）用 20 个 `(S % 5, S % 4)` 分块的纯内核 `decide +kernel` 验证 `d = 299` 的 `4tri` 欧拉旋转覆盖（`[97, 98, 97, 96]` 共 388 个矩阵），证毕 **`conjecture5_m5_pos_density_299`**（`89401k + 61090`，密度 `1/299²`）及其 `Conjecture4At`、`Conjecture2At` 推论。

### 9.3 Congruence-Class Representation of `2X² + 5Y² + 10Z²` (`DicksonRegular2510`) & `m = 4` Positive Density (`D = 1309`) / `2X² + 5Y² + 10Z²` 同余类表示定理与 `m = 4` 正密度

**English.** `DicksonRegular2510.lean` (`1,111` lines) gives a Minkowski-free, descent-free proof of **`dickson_2_5_10_of_mod_40`**: for every `M : ℕ` with `M % 8 = 7` and `M % 5 = 2`, there exist `X, Y, Z : ℤ` such that `2X² + 5Y² + 10Z² = M`. The proof combines an explicit `det = 100` symmetric integer Gram matrix construction with genus reduction (`genus_2_5_10_represents_diag`: elementary 3D Hermite bound `27 m₁³ ≤ 6400 ⟹ m₁ ≤ 6`, mod-5 and mod-8 exclusions forcing `m₁ ∈ {2, 5}`, and orthogonal splitting to `diag(2, 5, 10)`). The genus reduction does not use real analysis; the construction of the Gram matrix uses Mathlib's Dirichlet theorem, so the representation theorem does. Using the exact bijection `2(10x₂ + 5x₃ - 4)² + 5(6x₁ - 1)² + 10(2x₂ - 5x₃ + 1)² = 120(p₅(x₁) + p₆(x₂) + p₇(x₃)) + 47`, `OeisA160324_M4PositiveDensity.lean` (`646` lines) certifies a `140`-matrix `O(2, 5, 10)` `8tri` cover at `Δ = 1309 = 7 × 11 × 17` (`[20, 17, 18, 18, 17, 16, 18, 16]`) over all `384` effective `(mod 4 × mod 3 × mod 5)` classes, proving **`conjecture5_m4_pos_density_1309`**: `∀ k : ℕ, Conjecture5At 4 (1713481 * k + 671113)` (density `1/1309²`), plus `conjecture4_m4_pos_density_1309` and `conjecture2_m4_pos_density_1309`.

**简体中文。** `DicksonRegular2510.lean`（1,111 行）给出 `2X² + 5Y² + 10Z²`（`M % 8 = 7, M % 5 = 2`）的无 Minkowski、无下降证明（显式 `det = 100` 整数 Gram 矩阵结合三维 Hermite 界 `27m₁³ ≤ 6400` 与属约化 `genus_2_5_10_represents_diag`）。其中属约化不使用实分析；Gram 矩阵的构造使用 Mathlib 的狄利克雷定理，故表示定理依赖实分析与复分析。借助精确椭球双射 `2(10x₂+5x₃-4)² + 5(6x₁-1)² + 10(2x₂-5x₃+1)² = 120(p₅+p₆+p₇)+47`，`OeisA160324_M4PositiveDensity.lean`（646 行）在 `384` 个有效同余类上验证 `Δ = 1309 = 7×11×17` 的 140 矩阵 `O(2, 5, 10)` `8tri` 覆盖，证毕 **`conjecture5_m4_pos_density_1309`**（`1713481k + 671113`，密度 `1/1309²`）及对应推论。

### 9.4 Complete Resolution of `conjecture2` at `m = 5` (`∀ n : ℕ`) & Pell / `m = 7` Sphere Identities / 猜想 2 的 `m = 5` 完整证明与 Pell/`m = 7` 球恒等式

**English.** Combining `conjecture5_m5_pos_density_299` with an explicit 1-step quadratic Hensel lift modulo `13²` and `23²` and the Chinese Remainder Theorem yields **`poly9_add_poly10_surj_mod_89401`**: for every residue `r`, there exist `x₃, x₄ < 89401` with `(p₉(x₃) + p₁₀(x₄)) % 89401 = r % 89401`, closing all sufficiently large `n` unconditionally. A 2-stage polygonal buffer bootstrap (`[7644, 15000]` 3-var → `[0, 3,871,125]` 4-var → `[0, 59,942,269,390]` 5-var) stitched with a 15-chunk pure-kernel base certificate (`[0..5]` 5-var, `[6..7643]` 4-var, `[7644..15000]` 3-var) proves **`conjecture2_m5_all_nat : ∀ n : ℕ, Conjecture2At 5 n`** with zero exceptions. The same module also proves **`pell_orthogonal_sphere_identity`** (generalizing `m = 3` to the infinite Pell family `m = 2w² + v²` where `2w² - v² = ±1`) and the `m = 7` sphere bijection **`m7_orthogonal_sphere_int`** / **`m7_sphere_exists`** (`S₇² + T₇² + U₇² = 2(336(n - r) + 451)`).

**简体中文。** 将 `conjecture5_m5_pos_density_299` 与模 `13²`、`23²` 的显式二次 Hensel 提升及中国剩余定理结合，证毕 **`poly9_add_poly10_surj_mod_89401`**（覆盖全部充分大的 `n`）；再通过两级多边形数缓冲自举（3 变元 `[7644, 15000]` → 4 变元 `[0, 3,871,125]` → 5 变元 `[0, 59,942,269,390]`）与 15 分块纯内核基例证书无缝拼接，无例外证毕 **`conjecture2_m5_all_nat : ∀ n : ℕ, Conjecture2At 5 n`**。同模块还证毕推广 `m = 3` 至无穷 Pell 族 `m = 2w² + v²` 的 **`pell_orthogonal_sphere_identity`** 与 `m = 7` 精确正交球双射 **`m7_orthogonal_sphere_int`** / **`m7_sphere_exists`**。

---

## 10. Phase 8 (`v7.0`): Split-Prime Same-Sphere Walk on `{5, 7, 13}` & Infinitely Many Primes `6n + 1` / 第八阶段结果

**Sources:** `OeisA160324_SplitWalkCore.lean` (`1,897` lines), `OeisA160324_SplitWalkW4_S1..S4.lean` (`276, 276, 276, 275` lines), and `OeisA160324_SplitWalk5713.lean` (`1,093` lines) — `4,093` lines total.

### 10.1 2-Wall Quarter-Sphere Reduction & Exact Tangent-Line Theorem / 两壁四分球面约简与精确切线定理

**English.** Previous `m = 3` positive-density theorems (`d = 23..59`) required a fixed square divisor `d² ∣ 6n + 1` and therefore excluded all primes `6n + 1`. To cover squarefree and prime values of `6n + 1` directly on the sphere `s² + t² + u² = 2(6n + 1)`, **`m3_of_two_wall_cone`** relaxes the 3-wall octant to the 2-wall quarter-sphere cone (`s - t ≥ 0`, `s + t - 2u ≥ 0`, using `x² = (-x)²`), and **`SplitWalk5713.tangent_line_sound`** proves that for any primitive Euler operator `A` (`Aᵀ A = p² I₃`, `A σ ≡ 0 mod p`, `σ · σ ≢ 0 mod p`), the normalized projective image `[A v₀ / p mod p]` of every `v₀ ≡ c σ (mod p)` lies in an exact **`p`-element tangent line** `T_p(A, σ) ⊂ Σ_p` (`5` of `15` for `p = 5`, `7` of `28` for `p = 7`, `13` of `91` for `p = 13`).

**简体中文。** 先前 `m = 3` 的正密度定理（`d = 23..59`）依赖固定平方因子 `d² ∣ 6n + 1`，无法覆盖素数 `6n + 1`。为直接在球面 `s² + t² + u² = 2(6n + 1)` 上覆盖无平方因子及素数情形，**`m3_of_two_wall_cone`** 利用 `x² = (-x)²` 将三壁八分锥放宽至两壁四分锥（`s - t ≥ 0, s + t - 2u ≥ 0`）；**`SplitWalk5713.tangent_line_sound`** 证明对任意本原欧拉算子 `A`（`Aᵀ A = p² I₃, A σ ≡ 0 mod p, σ · σ ≢ 0 mod p`），一切满足 `v₀ ≡ c σ (mod p)` 的射影点 `[A v₀ / p mod p]` 必落入精确的 **`p` 元切线** `T_p(A, σ) ⊂ Σ_p`（`p = 5, 7, 13` 分别仅含 `5/15, 7/28, 13/91` 个状态）。

### 10.2 Small-Sphere Phantom Obstruction, Closed-Cone Farkas & `703.8×` Lazy Mod-36 Compression / 小球面幻影障碍与惰性模 36 压缩

**English.** Coupled `{5, 7}` walks (`{I, A/5, B/7, BA/35}` + left `R₃/3`) cover `W₄ = 391 / 420` states under `4tri`, and decoupled `{T₅, T₇, R₃}` avalanche closure reaches `409 / 420` in `7` hops (`18` states). A complete census up to `n ≤ 50,000` identifies only `7` interior 2-wall phantoms (`{1, 4, 5, 9, 26, 35, 74}`); the single sphere **`n = 26` (`M = 157`, `2M = 314`)** accounts for the stubborn `{5, 7}` states, and adding **`p = 13`** kills it directly since `(-314 / 13) = -1`. Global operator reachability across all `32` operators (`p ∈ {3, 5, 7, 13}`) is certified by exact Carathéodory ≤ 3-term integer Farkas refutations (`farkas_impossible`), eliminating all Weyl tie-breaking geometry. Lazy mod-36 compression achieves **`703.8×` reduction**: `1,290 / 1,564` `W₄` slots (`82.5%`) close purely mod `12` with zero `R₃` lifts, leaving only `640` uncovered mod-12 classes lifted to mod `36` (`35,180` m12 + `1,046` r3 matrices partitioned into 4 parallel shards `S1..S4`). Layer 3 (`409 → 420`, `1,001` triples) closes `993` decoupled `C/13 → W*`, `7` multi-matrix Farkas triples (`13` inequalities total), and `1` final self-avoiding triple `(0, 14, 63)`.

**简体中文。** 耦合 `{5, 7}` 游走（叠加左乘 `R₃/3`）在 `4tri` 下覆盖 `W₄ = 391 / 420` 个状态，经 `7` 跳解耦切线雪崩（`18` 个状态）推进至 `409 / 420`。`n ≤ 50,000` 的两壁内部幻影普查仅发现 `7` 个幻影（`{1, 4, 5, 9, 26, 35, 74}`），其中单个小球面 **`n = 26`（`2M = 314`）**阻挡了剩余 `{5, 7}` 状态，引入 **`p = 13`** 后由 `(-314 / 13) = -1` 立即消除。全部 `32` 个算子的全局可达性均由 ≤ 3 项整数 Carathéodory-Farkas 反证证书（`farkas_impossible`）认证，完全无需形式化 Weyl 边界破平规则。惰性模 36 压缩实现 **`703.8×` 缩减**：`1,564` 个槽位中 `1,290` 个（`82.5%`）纯模 12 闭合，仅 `640` 个未覆盖类提升至模 36（4 个并行分片 `S1..S4`）。第三层（`409 → 420`，`1,001` 个三元组）由 `993` 个解耦跳、`7` 个多矩阵 Farkas 三元组（仅 `13` 条不等式）与 `1` 个自避终态 `(0, 14, 63)` 全部闭合。

### 10.3 Headline Theorems & Infinitely Many Primes `6n + 1` / 核心定理与无穷素数推论

**English.** Combining `sum_three_squares_of_two_mul_odd`, Weyl normalization, and all `38,220 / 38,220` certified states yields **`conjecture5_m3_split_5_7_13`** and **`conjecture1_split_5_7_13`**: for every `n : ℕ` with `(6n+1) % 5 ∈ {2,3}`, `(6n+1) % 7 ∈ {3,5,6}`, and `(6n+1) % 13 ∈ {2,5,6,7,8,11}` (`36 / 455 ≈ 7.912%` of all `ℕ`, covering **`12.5%` of all primes `6n + 1`**), `Conjecture5At 3 n` and `0 < a n` hold unconditionally. Applying Mathlib's `Nat.forall_exists_prime_gt_and_modEq` at `r₀ = 73 mod 2730` proves **`conjecture1_infinitely_many_primes`**: `∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.Prime (6 * n + 1) ∧ 0 < a n`.

**简体中文。** 联合偶球面定理 `sum_three_squares_of_two_mul_odd`、Weyl 归一化与全部 `38,220 / 38,220` 认证状态，无条件证毕 **`conjecture5_m3_split_5_7_13`** 与 **`conjecture1_split_5_7_13`**（覆盖模 `455` 下 `36` 个同余类，即全体自然数的 **`36 / 455 ≈ 7.912%`** 与全体形如 `6n + 1` 的素数的 **`12.5%`**）。借助 Mathlib 的狄利克雷素数定理（`r₀ = 73 mod 2730`）进一步导出 **`conjecture1_infinitely_many_primes`**：对任意 `N`，存在 `n ≥ N` 使得 `6n + 1` 为素数且 `0 < a n`。

### 10.4 Phase 8A / 8B Reconnaissance Boundary Notes / 第八阶段 A/B 侦察边界说明

**English.** Two archived read-only reconnaissance probes map the next boundaries without modifying any proof module: (1) **Phase 8A.1 (`phase8a_split_expand_recon.json`):** the phantom-free 2-prime pair `{13, 17}` (`13,923` states) projects `~53,687` slots / `36` shards / `~50.2 min` CI under `4tri` (and only `57.2%` / `78.0%` `W` coverage on `0split` / `2split`), exceeding a practical CI budget; Route A1 (`{5, 13}` `4tri`, `1,365` states) reaches `1,351 / 1,365` with `p = 7` closing `392/392` decoupled, while `p = 11` and `p = 17` retain `11` and `7` surviving triples under pure `mod 36` joint Farkas — all `7` shared triples sit on the `n = 11` (`2M = 134`) sphere where `(-134/7) = -1` kills them immediately. (2) **Phase 8B.1 (`colab_phase8b_m4_complete.json`):** on `m = 4`'s regular ellipsoid `2X² + 5Y² + 10Z² = 120N + 47`, `O(2, 5, 10; 1)` has order **`8`** (diagonal sign flips only, versus `48` for `m = 3`) and all `4` universal `p = 3` Hecke operators are 2D planar rotations; empirical failure rates decay slowly (`{3, 13}`: `67.80%`, `{3, 7, 13}`: `38.00%`, `{3, 7, 11, 13}`: `7.33%`, `{3, 7, 11, 13, 17}`: `0/300` at `~25M` state tuples), so `m = 4` Hecke walks were formally pivoted.

**简体中文。** 两份归档只读侦察证书刻画了当前方法的边界：（1）**8A.1** 显示 `{13, 17}` 在 `4tri` 下预计需约 `50.2` 分钟 CI（`36` 分片），而 `{5, 13}`（`4tri`, `1,351/1,365`）在 `p = 7` 上完全闭合（`392/392`），但在 `p = 11, 17` 的纯模 `36` 联合 Farkas 下仍留 `11` 与 `7` 个三元组（7 个共有三元组对应 `n = 11, 2M = 134` 球面，恰好被 `(-134/7) = -1` 消除）；（2）**8B.1** 揭示 `m = 4` 正则椭球 `O(2,5,10;1)` 仅含 **`8`** 个对角符号翻转（对比 `m = 3` 的 `48` 个对称）且 `p = 3` 算子均为二维平面旋转，需 `~243` 个球面点（5 个分裂素数，约 `25M` 状态）才能趋近零失败，因此已正式转向/跳过 `m = 4` Hecke 游走路线。

---

## 11. Phase 9 (`v8.0`): Complete Resolution of Conjecture 2 for All `m ≥ 5` / 第九阶段：一切 `m ≥ 5` 上猜想 2 的完整证明

**Sources:** `proofs/OeisA160324_Conjecture2AllLargeM.lean` (`1,406` lines), `proofs/RegularForm123.lean` (`1,203` lines), & `proofs/OeisA160324_Conjecture2M6M7Complete.lean` (`1,780` lines) — `4,389` lines total.

### 11.1 Symmetric Outside-In Pairing & Uniform Linear Threshold (`m ≥ 8`) / 对称外向内配对与一致线性阈值

**English.** Phase 9A (`proofs/OeisA160324_Conjecture2AllLargeM.lean`, `1,406` exact LF lines, `5` audited theorems) proves the exact index-cancelling pairing identity **`symmetric_pairing_pair`**: $p_{m+1+i}(x) + p_{2m-i}(x) = (3m-3)T_x + 2x$. Pairing four outer summand pairs reduces them to a single `CauchyPolygonal.nathanson_cauchy_lemma` call, yielding the uniform linear threshold **`conjecture2_large_ge_13`** (`∀ m ≥ 13, ∀ n ≥ 650(3m-3), Conjecture2At m n`) using two boolean toggle summands and slack $r \le m - 10$. Stitching `conjecture2_quadratic`, two-step `conjecture2_buffer_extend` (`20 ≤ m ≤ 39`), and `conjecture2_quintic` (`m ≥ 40`) yields the certificate-free **`conjecture2_all_m_ge_20`**. Compact residue-table large-$n$ engines and prefix witness bases (with `wits_m8` chunked into 4×63 blocks to stay within default `maxRecDepth`) close `m ∈ {8..19}`, proving **`conjecture2_all_m_ge_8`** (`∀ m n, 8 ≤ m → Conjecture2At m n`) and **`conjecture2_m5_and_all_ge_8`**.

**简体中文。** 9A 阶段（`OeisA160324_Conjecture2AllLargeM.lean`，`1,406` 行，`5` 个审计定理）利用精确指标抵消恒等式 **`symmetric_pairing_pair`**：$p_{m+1+i}(x)+p_{2m-i}(x)=(3m-3)T_x+2x$，将四对外层多边形数约简为单次 `CauchyPolygonal.nathanson_cauchy_lemma` 调用，从而对一切 $m\ge 13, n\ge 650(3m-3)$ 证毕一致线性阈值 **`conjecture2_large_ge_13`**。联合二次界、两步缓冲扩展（$20\le m\le 39$）与五次界（$m\ge 40$）导出零证书 **`conjecture2_all_m_ge_20`**；再以紧凑余数表与前缀证书闭合 $m\in\{8,\dots,19\}$，证毕 **`conjecture2_all_m_ge_8`** 与 **`conjecture2_m5_and_all_ge_8`**。

### 11.2 Congruence-Class Representation by `X² + 2Y² + 3Z²` (`RegularForm123`) / `X² + 2Y² + 3Z²` 同余类表示定理

**English.** `proofs/RegularForm123.lean` (`1,203` exact LF lines, `2` audited theorems) gives Minkowski-free proofs of **`genus_1_2_3_represents_diag`**, which does not use real analysis, and **`regular_1_2_3_of_mod_24`**, which uses Mathlib's Dirichlet theorem: every `M` with `M % 24 = 11` is represented by $X^2 + 2Y^2 + 3Z^2$ over $\mathbb{Z}$. For any positive-definite symmetric integer Gram matrix $G$ of determinant `6`, the elementary 3D Hermite bound gives $27 m_1^3 \le 64 \cdot 6 = 384 \implies m_1 \le 2$. Parity eliminates $m_1 = 2$ (both reduced classes are even-valued, contradicting odd $G_{00} = M$). Crucially, mod-8 does **not** separate $\mathrm{diag}(1,2,3)$ from $\mathrm{diag}(1,1,6)$ because $11 = 2^2 + 1^2 + 6\cdot 1^2 \equiv 3 \pmod 8$. Instead, we use a **mod-3 isotropic-outside-radical unimodular invariant** $\exists v,\; 3 \mid v^\top G v \land \neg(\forall i,\; 3 \mid (Gv)_i)$: on the Ankeny Gram matrix $[[M,0,1],[0,q,b],[1,b,c]]$ ($M\equiv 2\pmod 3, q\equiv 1\pmod{24}$), $v = [1,1,0]^\top$ gives $v^\top Gv = M+q\equiv 0\pmod 3$ while $(Gv)_0 = M \equiv 2 \not\equiv 0 \pmod 3$; on $\mathrm{diag}(1,1,6)$, $3 \mid (x^2 + y^2 + 6z^2)$ forces $3 \mid x$ and $3 \mid y$, forcing $3 \mid (Gv)_i$ for all $i$ — contradiction.

**简体中文。** `RegularForm123.lean`（`1,203` 行，`2` 个审计定理）给出无需 Minkowski 定理的证明 **`genus_1_2_3_represents_diag`**（不使用实分析）与 **`regular_1_2_3_of_mod_24`**（使用 Mathlib 的狄利克雷定理）：一切满足 `M % 24 = 11` 的自然数均可表为 $X^2+2Y^2+3Z^2$。对行列式为 `6` 的正定对称整矩阵，三维 Hermite 界给出 $27m_1^3\le 384\implies m_1\le 2$；奇偶性排除 $m_1=2$。关键之处在于模 8 无法区分 $\mathrm{diag}(1,2,3)$ 与 $\mathrm{diag}(1,1,6)$（因 $11=2^2+1^2+6\cdot 1^2$），故改用**模 3 根外迷向幺模不变量** $\exists v,\; 3\mid v^\top Gv \land \neg(\forall i,\; 3\mid(Gv)_i)$：在 Ankeny 矩阵上取 $v=[1,1,0]^\top$ 即满足，而在 $\mathrm{diag}(1,1,6)$ 上 $3\mid(x^2+y^2+6z^2)$ 必迫使 $3\mid x,y$，从而导出矛盾。

### 11.3 Shared `(8, 10, 11)` `D = 11,951` Cover, 3-Prime Smooth Hensel Lift & `conjecture2_all_m_ge_5` / 共享 `(8,10,11)` 覆盖与 `conjecture2_all_m_ge_5`

**English.** `proofs/OeisA160324_Conjecture2M6M7Complete.lean` (`1,780` exact LF lines, `5` audited theorems) establishes the exact shared `(8, 10, 11)` ellipsoid identity $(24y-9)^2 + 2(18z-7)^2 + 3(12x-4)^2 = 144(p_8(x)+p_{10}(y)+p_{11}(z)) + 227$. Unlike Candidate A (the `(8, 9, 10)` sphere, which required `258,048` CRT classes and a `768` mat/cone lower bound), maximal-order reduced $O(1, 2, 3)$ similarities (`R / gcd(D, entries)`) shrink the effective CRT space to just **`288 = 16 × 18` classes**. At **`D = 11,951 = 17 × 19 × 37`**, a **`4tri` partition of `96` matrices (`24` mats/cone)** verified by pure-kernel `decide +kernel` proves **`subtriple_8_10_11_pos_density_11951`** ($\forall k,\; \exists x,y,z,\; p_8(x)+p_{10}(y)+p_{11}(z) = 142{,}826{,}401k + 82{,}323{,}549$). Explicit 1-step quadratic Hensel lifting at $q \in \{17, 19, 37\}$ plus CRT proves **`poly9_add_poly12_surj_mod_142826401`**, closing the tail $n \ge 1.734 \times 10^{17}$ for both `m = 6` and `m = 7`. Packed base-128 witness bases (`m = 6`: `small=7, 4var=5,539, 3var=1,455`; `m = 7`: `small=17, 4var=2,484`) and 3-step `poly_step_cover_9b` bootstrap reach `578,957,059,289,886,437` (`m = 6`) and `810,588,984,691,265,801` (`m = 7`), proving **`conjecture2_m6_all_nat`**, **`conjecture2_m7_all_nat`**, and the unified headline theorem **`conjecture2_all_m_ge_5`** (`∀ m n : ℕ, 5 ≤ m → Conjecture2At m n`), reducing Zhi-Wei Sun's unrestricted Conjecture 2 to just **`m ∈ {3, 4}`**.

**简体中文。** `OeisA160324_Conjecture2M6M7Complete.lean`（`1,780` 行，`5` 个审计定理）建立共享 `(8,10,11)` 椭球恒等式 $(24y-9)^2+2(18z-7)^2+3(12x-4)^2 = 144(p_8(x)+p_{10}(y)+p_{11}(z))+227$。相对候选方案 A（`258,048` 个 CRT 类），极大序约化 $O(1,2,3)$ 相似矩阵将有效 CRT 空间压缩至仅 **`288 = 16 × 18`** 类。在 **`D = 11,951 = 17 × 19 × 37`** 处，纯内核 `decide +kernel` 验证的 **`4tri` 共 `96` 矩阵（每锥 `24` 个）**证毕 **`subtriple_8_10_11_pos_density_11951`**；在 $q\in\{17,19,37\}$ 上的三素数光滑 Hensel 提升加 CRT 证毕 **`poly9_add_poly12_surj_mod_142826401`**，完全覆盖 $n\ge 1.734\times 10^{17}$ 尾部。配合 base-128 压缩见证表与三步 `poly_step_cover_9b` 分别推进至 $5.789\times 10^{17}$ 与 $8.105\times 10^{17}$，证毕 **`conjecture2_m6_all_nat`**、**`conjecture2_m7_all_nat`** 与 **`conjecture2_all_m_ge_5`**，将孙智伟一般猜想 2 约简至仅剩 **`m ∈ {3, 4}`**。

---

## 12. Phase 10 (`v9.0`): Complete Resolution of Conjecture 2 for `m = 4` (`∀ m ≥ 4`) and Equivalence `conjecture2 ↔ conjecture1` / 第十阶段：`m = 4` 上猜想 2（一切 `m ≥ 4`）的完整证明与等价定理 `conjecture2 ↔ conjecture1`

**Sources:** `proofs/RegularForm123_ThreeMulOdd.lean` (`332` lines), `proofs/OeisA160324_Conjecture2M4Base_S1.lean` (`577` lines), `proofs/OeisA160324_Conjecture2M4Base_S2.lean` (`541` lines), `proofs/OeisA160324_Conjecture2M4Base_S3.lean` (`541` lines), `proofs/OeisA160324_Conjecture2M4Base_S4.lean` (`521` lines), & `proofs/OeisA160324_Conjecture2M4Complete.lean` (`867` lines) — `3,379` lines total.

### 12.1 Unified Mod-`24m₀` Ankeny Construction (`RegularForm123_ThreeMulOdd`) / 统一模 `24m₀` Ankeny 构造

**English.** `proofs/RegularForm123_ThreeMulOdd.lean` (`332` exact LF lines, `1` audited theorem) proves **`regular_1_2_3_of_three_mul_odd`**: for every odd `m₀ : ℕ`, there exist `U, W, V : ℤ` with $U^2 + 2W^2 + 3V^2 = 3m_0$ and $\neg(3 \mid U \land 3 \mid W)$. Rather than splitting on $m_0 \bmod 3$, a unified mod-`24m₀` CRT construction supplies a positive-definite Ankeny Gram matrix of determinant `6` satisfying the exact mod-3 isotropic-outside-radical condition and reuses `RegularForm123.genus_1_2_3_represents_diag` verbatim.

**简体中文。** `RegularForm123_ThreeMulOdd.lean`（`332` 行，`1` 个审计定理）证毕 **`regular_1_2_3_of_three_mul_odd`**：对一切奇数 $m_0$，存在 $U,W,V\in\mathbb{Z}$ 使 $U^2+2W^2+3V^2=3m_0$ 且 $\neg(3\mid U \land 3\mid W)$。该证明通过统一的模 `24m₀` 中国剩余定理构造（无需按 $m_0\bmod 3$ 分情形），直接复用 `RegularForm123.genus_1_2_3_represents_diag`。

### 12.2 Signed `(p₅, p₆, p₈)` Ellipsoid Bijection & `D = 125` `16tri` Cover / 带符号椭球双射与 `D = 125` 覆盖

**English.** Picking sign $s \in \{+1, -1\}$ so that $4 \mid X - sY$ maps the subtriple $(p_5(x), p_6(y), p_8(w))$ onto the regular ellipsoid $U^2 + 2W^2 + 3V^2 = 6N + 3$ with exact `D`-orthogonal target cone $(U + 3V \ge 0,\; s(U - V) \ge 0,\; W \ge 0)$. Across all `128` reduced `O(1, 2, 3)` similarity matrices at **`D = 125`** (`16tri` partition, `[8] × 16`), every matrix satisfies $2 \mid R_{01}$, $2 \mid R_{21}$, and $4 \mid (R_{01} - R_{21})$, keeping the mod-4 divisibility condition sound over just **`96` non-radical CRT classes**. Pure-kernel `decide +kernel` over all `16` sub-cones proves **`subtriple_5_6_8_pos_density_125`** ($\forall k \in \mathbb{N},\; \exists x, y, w \in \mathbb{N},\; p_5(x) + p_6(y) + p_8(w) = 15{,}625k + 7{,}812$).

**简体中文。** 选取符号 $s\in\{+1,-1\}$ 使 $4\mid X-sY$，可将 $(p_5(x),p_6(y),p_8(w))$ 双射至正则椭球 $U^2+2W^2+3V^2=6N+3$，并配以精确 `D`-正交目标锥 $(U+3V\ge 0,\; s(U-V)\ge 0,\; W\ge 0)$。在 **`D = 125`** 的 `16tri` 剖分（`[8] × 16`，共 `128` 个约化 `O(1,2,3)` 相似矩阵）下，所有矩阵均满足 $2\mid R_{01}$、$2\mid R_{21}$ 与 $4\mid(R_{01}-R_{21})$，仅需 **`96` 个非根 CRT 类**即可由纯内核 `decide +kernel` 证毕 **`subtriple_5_6_8_pos_density_125`**（$p_5(x)+p_6(y)+p_8(w)=15{,}625k+7{,}812$）。

### 12.3 `p₇` Mod `5⁶` Hensel Bijection, `Init`-Only Shards, `conjecture2_all_m_ge_4` & `conjecture2_iff_conjecture1` / Hensel 双射、分片见证与核心等价定理

**English.** Because $p_7(z) = z(5z - 3)/2$ has derivative $5z - 3/2 \equiv 1 \pmod 5$ everywhere, $p_7 : \mathbb{Z}/5^j\mathbb{Z} \to \mathbb{Z}/5^j\mathbb{Z}$ is a bijection for every $j \ge 1$ (base $j = 1$ is $z = r \bmod 5$; explicit Hensel step $t = q \bmod 5$). This proves **`poly7_surj_mod_15625`** ($\forall r,\; \exists z < 15{,}625,\; p_7(z) \equiv r \pmod{15{,}625}$), closing all $n \ge p_7(15{,}624) + 7{,}812 = 610{,}257{,}816$. A single `Nat.findGreatest` `p₇` step ($z \le 15{,}624$, max gap $78{,}121$) bridges $[1{,}118..610{,}257{,}816]$ onto $[1{,}118..79{,}239]$, where four `Init`-only shards (`S1..S4`, `2,180` lines total, packing `200` 21-bit witnesses per hex `Nat` literal, compiling in `6.3–7.7s` each under default `maxHeartbeats`) cover $[0..79{,}239]$ together with `8` explicit `z = 1` fixes ($\{4, 25, 82, 95, 130, 164, 206, 1117\}$). This proves **`conjecture2_m4_all_nat`** ($\forall n : \mathbb{N},\; \mathrm{Conjecture2At}\; 4\; n$), which unites with `conjecture2_all_m_ge_5` to give **`conjecture2_all_m_ge_4`** ($\forall m, n : \mathbb{N},\; 4 \le m \to \mathrm{Conjecture2At}\; m\; n$) and the formal equivalence **`conjecture2_iff_conjecture1`** ($(\forall m > 2, \forall n : \mathbb{N},\; \mathrm{Conjecture2At}\; m\; n) \leftrightarrow (\forall n : \mathbb{N},\; 0 < a(n))$).

**简体中文。** 因七边形数 $p_7(z)=z(5z-3)/2$ 的导数恒满足 $5z-3/2\equiv 1\pmod 5$，故 $p_7$ 在每个 $\mathbb{Z}/5^j\mathbb{Z}$ 上均为双射（基例 $z=r\bmod 5$，显式 Hensel 步 $t=q\bmod 5$），从而证毕 **`poly7_surj_mod_15625`** 并闭合 $n\ge 610{,}257{,}816$。单步 `Nat.findGreatest`（$z\le 15{,}624$，最大步长 $78{,}121$）将 $[1{,}118..610{,}257{,}816]$ 桥接至 $[1{,}118..79{,}239]$；4 个仅依赖 `Init` 的 `HexBigNat` 分片（`S1..S4`，每字面量打包 `200` 个 21 位见证，单片编译 `6.3–7.7s`）连同 8 个显式 $z=1$ 修正值完整覆盖 $[0..79{,}239]$，证毕 **`conjecture2_m4_all_nat`**、**`conjecture2_all_m_ge_4`** 与形式等价定理 **`conjecture2_iff_conjecture1`**，将孙智伟一般猜想 2 完全约简为 `m = 3` 处的猜想 1。

---

## 13. Phase 11 (`v10.0` / `v10.1`): `{5, 13}` Split-Prime Same-Sphere Walk with Killers `{7, 29, 37, 41}` (`17.026%` of `ℕ`, `23.438%` of Primes `6n + 1`) / 第十一阶段：`{5, 13}` 模 36 分裂素数同球游走与消除素数 `{7, 29, 37, 41}`

**Sources:** `20` new proof modules (`7,659` exact LF lines, `1,381,518` bytes): `proofs/OeisA160324_SplitWalk513Core.lean` (`2,041` lines), `proofs/OeisA160324_SplitWalk513W4_S1.lean`..`S13.lean` (`S1..S9`: `277` lines each; `S10..S13`: `276` lines each; `3,597` lines total), `proofs/OeisA160324_SplitWalk513WStar.lean` (`364` lines), `proofs/OeisA160324_SplitWalk513_K7.lean` (`124` lines), `proofs/OeisA160324_SplitWalk513_K29.lean` (`341` lines), `proofs/OeisA160324_SplitWalk513_K37.lean` (`321` lines), `proofs/OeisA160324_SplitWalk513_K41.lean` (`344` lines), and `proofs/OeisA160324_SplitWalk513_7_29_37_41.lean` (`527` lines).

### 13.1 `{5, 13}` Shared `4tri` Mod-36 Base & 4-Hop Avalanche (Zero `mod 108`) / 共享 `4tri` 基集与四跳雪崩闭包

**English.** Keeping strictly to `mod 36` (zero `mod 108` machinery, zero square-divisor hypothesis), the `{5, 13}` shared `4tri` base covers **`W_4 = 1,270 / 1,365`** projective states across **`5,080` slots** (`4,068` zero-`R₃` pure mod-12, `80.08%`), storing `110,685` mod-12 matrices and `3,942` `R₃` matrices across `13` parallel shards (`S1..S13`, compiling under `-DwarningAsError=true` and default `maxHeartbeats`). A 4-hop tangent-line avalanche (`hops = [40, 25, 10, 6]`, `81` states) in `OeisA160324_SplitWalk513WStar.lean` expands `W_4` to **`W* = 1,351 / 1,365`**, leaving exactly **`B_14 = 14`** stubborn pairs.

**简体中文。** 严格限定于 `mod 36`（零 `mod 108`、零平方因子假设），`{5, 13}` 共享 `4tri` 基集覆盖 **`W_4 = 1,270 / 1,365`** 个射影状态（共 `5,080` 个槽位，其中 `4,068` 个纯模 12 槽位无需 `R₃`，占比 `80.08%`），分片存储于 13 个并行模块（`S1..S13`）。随后由 `OeisA160324_SplitWalk513WStar.lean` 执行 4 跳切线雪崩闭包（`hops = [40, 25, 10, 6]`），将 `W_4` 扩充至 **`W* = 1,351 / 1,365`**，仅余 **`B_14 = 14`** 个顽固状态对。

### 13.2 Exact Mod-36 Killer Criterion, Four Killer Primes & Kernel Optimizations / 消除素数准则与内核优化

**English.** As diagnosed in Phase 8A.1, the surviving boundary obstruction at `n = 11` (`M = 67`, `2M = 134`) is eliminated by split primes satisfying the exact criterion `(-14/p) ≤ 0` and `(-134/p) = -1` (for `p ≤ 61`, the qualifying primes are `{7, 29, 31, 37, 41}`). We formalize the four killer primes **`{7, 29, 37, 41}`** using operator-level escape bitmasks (`escMaskP` / `opEscapesP`) and `O(p²)` sorted projective completeness (`sortedCovers`), closing all **`28,378` triples** (`28,353` decoupled, `25` non-decoupled = **`50` Farkas certs** + **`5` Wave-1 `it1`**, `surv = 0`): `K7` (`392/392` decoupled), `K29` (`6,075/6,090`, `f2 = 4, f3 = 3, fr3 = 3, it1 = 5`, `30` Farkas certs), `K37` (`9,836/9,842`, `f2 = 2, f3 = 4`, `14` Farkas certs), and `K41` (`12,050/12,054`, `f2 = 1, f3 = 3`, `6` Farkas certs).

**简体中文。** 针对第 8A.1 阶段诊断出的 `n = 11`（`2M = 134`）边界障碍，凡满足 `(-14/p) ≤ 0` 且 `(-134/p) = -1` 的分裂素数（`p ≤ 61` 中为 `{7, 29, 31, 37, 41}`）均可消除之。借助算子级逃逸位掩码（`escMaskP` / `opEscapesP`）与 `O(p²)` 排序射影完备性检验（`sortedCovers`），四个模块 `K7`, `K29`, `K37`, `K41` 完整闭合全部 **`28,378` 个三元组**（`28,353` 个解耦，`25` 个非解耦 = **`50` 条 Farkas 证书** + **`5` 条第一波 `it1`**，`surv = 0`）。

### 13.3 Headline Theorems & Exact CRT Densities / 主定理与精确中国剩余定理密度

**English.** `OeisA160324_SplitWalk513_7_29_37_41.lean` (`527` lines, `5` audited theorems) proves unconditionally (via pure `isSplit513KillersMod` and a 6-prime CRT bijection over `Q = 5 × 13 × 7 × 29 × 37 × 41 = 20,016,815` using `Nat.ModEq`, `Nat.Coprime.mul_dvd_of_dvd_of_dvd`, and `List.countP`):
- `conjecture5_m3_split_5_13_killers_7_29_37_41`, `conjecture1_split_5_13_killers_7_29_37_41`, and `conjecture2_m3_split_5_13_killers_7_29_37_41`;
- **`conjecture1_split_5_13_nat_density`:** `3,408,132 / 20,016,815 = 37,452 / 219,965 > 17 / 100` (**`≈ 17.0263%` of `ℕ`**, `2.15×` Phase 8);
- **`conjecture1_split_5_13_prime_density`:** `2,721,600 / 11,612,160 = 15 / 64` (**`23.4375%` of coprime/prime classes `6n + 1`**, `93.75%` of the `{5, 13}` `25%` ceiling).

**简体中文。** `OeisA160324_SplitWalk513_7_29_37_41.lean`（`527` 行，`5` 个审计定理）基于 `Q = 20,016,815` 上的六素数中国剩余定理双射，无条件证毕猜想 1、猜想 5（`m = 3`）与猜想 2（`m = 3`）在精确自然数密度 **`37,452 / 219,965 > 17 / 100`（约 `17.0263%`）**及互素/素数类 `6n + 1` 密度 **`15 / 64 = 23.4375%`** 上成立。

---

## 14. Verification Engineering & Complete 157-Theorem Axiom Audit / 形式化验证与 157 个定理公理审计

`scripts/verify_lean.ps1` (`-ChangedOnly` and `-Full` modes) and root `lake build` (with per-library `moreLeanArgs = ["-DwarningAsError=true"]` on all 49 `proofs/` libraries in `lakefile.toml`) verify **49 proof modules, 34,436 exact LF/`wc -l` lines, 157 audited theorems, zero forbidden tokens, zero errors/warnings**. The `sorry` stubs in `Challenge.lean` are intentional statement-only interfaces for Palomar `lake comparator` (**18 declarations**); `proofs/*.lean` and `Solution.lean` are 100% `sorry`-free. Standalone PR snapshots (`SumThreeSquares_MathlibPR.lean`, `1,564` lines; `CauchyPolygonal_MathlibPR.lean`, `2,258` lines; packaged in `ClassicalNumberTheory` [9]) compile cleanly under `-DwarningAsError=true`, and `pytest -v scripts/verify_witnesses.py` passes **`12 passed`**.

**AI Disclosure & Archival Status.** This formalization was developed with assistance from **Gemini** and **Google Antigravity** (numerical reconnaissance, proof drafting, and refactoring), under human architecture, mathematical review, and strict mechanical verification by the Lean `4.36.0` kernel (matching `formalization.yaml`). **Claude Code** assisted later with text and metadata corrections and the dependency trace reported in Section 16; it did not write or change any proof in `proofs/`. The earlier `v5.0.0` Palomar Registry submission was withdrawn and `google-deepmind/formal-conjectures#12029` closed; this repository is archived as an independent GitHub/Zenodo formalization (Concept DOI `10.5281/zenodo.25709353`).

**简体中文。** `scripts/verify_lean.ps1`（支持 `-ChangedOnly` 与 `-Full`）及根 `lake build`（在 `lakefile.toml` 中对全部 49 个 `proofs/` 库启用 `-DwarningAsError=true`）验证 **49 个证明模块、34,436 行精确 LF/`wc -l`、157 个审计定理**均无禁用词、无警告且仅依赖 Lean 标准公理。注：`Challenge.lean` 中的 `sorry` 仅为 Palomar `lake comparator` 所需的接口占位符（共 18 条声明），`proofs/*.lean` 与 `Solution.lean` 均为 100% 零 `sorry`。本形式化工作在人工架构、审查与 Lean `4.36.0` 内核严格检验下，借助 **Gemini** 与 **Google Antigravity** 辅助完成（与 `formalization.yaml` 一致）。**Claude Code** 其后协助修订文字与元数据并完成第 16 节所述的依赖追踪，未编写或改动 `proofs/` 中的任何证明。早期 `v5.0.0` Palomar 提交已撤回且 `formal-conjectures#12029` 已关闭；本仓库作为独立 GitHub/Zenodo 形式化成果归档（Concept DOI `10.5281/zenodo.25709353`）。

| Module / 模块 | Theorem / Lemma | Axioms / 依赖公理 |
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
| `SuperQuadratic` | `conjecture4_beyond_quadratic` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `eureka_step_overlap_tight` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_tight_interval` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_cubic_exact` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_cubic` | `[propext, Classical.choice, Quot.sound]` |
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
| `SquareDivisors` | `conjecture4_m3_pos_density_49` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture4_m3_pos_density_35` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_m3_pos_density_49` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_m3_pos_density_35` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `exists_remainder_dvd_sq` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_buffer_extend` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture4_slack2_interval` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_quintic` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `eureka_step_overlap_general` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_degree_tower` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_exists_of_conjecture4At_three` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_of_conjecture4At_three` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_pos_density_49` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_pos_density_35` | `[propext, Classical.choice, Quot.sound]` |
| `LegendreThreeSquares` | **`sum_three_squares_of_mod_eight_eq_one_or_five`** | `[propext, Classical.choice, Quot.sound]` |
| `LegendreThreeSquares` | `not_sum_three_squares_of_four_pow_mul_eight_add_seven` | `[propext, Classical.choice, Quot.sound]` |
| `LegendreThreeSquares` | `legendre_sum_three_squares_int_iff` | `[propext, Classical.choice, Quot.sound]` |
| `LegendreThreeSquares` | **`legendre_sum_three_squares_iff`** | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `rot3_tri_balance` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `skew_layer_bridged_by_neighbors` | `[propext, Quot.sound]` |
| `MultiLayer` | **`conjecture4_beyond_quadratic_v4`** | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | **`conjecture2_cubic_sharpened`** | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | **`conjecture2_degree_tower_sharpened`** | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_of_rotation_cover_0split` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_of_rotation_cover_2split` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_of_rotation_cover_0split` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_of_rotation_cover_2split` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_m3_pos_density_31` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_m3_pos_density_43` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_m3_pos_density_53` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture4_m3_pos_density_55` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture2_m3_pos_density_31` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture2_m3_pos_density_43` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture2_m3_pos_density_53` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture2_m3_pos_density_55` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_pos_density_31` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_pos_density_43` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_pos_density_53` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | `conjecture1_pos_density_55` | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | **`conjecture1_of_dvd_union_phase5`** | `[propext, Classical.choice, Quot.sound]` |
| `MultiLayer` | **`conjecture1_union_density_gt_quarter_percent`** | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_triangular` | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_square` | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `nathanson_cauchy_lemma` | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_strong_large` | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_strong_small` | `[propext, Quot.sound]` |
| `CauchyPolygonal` | `cauchy_polygonal_strong` | `[propext, Classical.choice, Quot.sound]` |
| `CauchyPolygonal` | **`cauchy_polygonal_number_theorem`** | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `a_eq_aFast` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture3_le_30`** | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture3_a_unbounded`** | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture5_m3_of_dvd_union_phase5`** | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `conjecture5_infinite_diagonal` | `[propext, Quot.sound]` |
| `EllipsoidAndC3` | `conjecture5_unbounded` | `[propext, Quot.sound]` |
| `EllipsoidAndC3` | **`cayley_ellipsoid_norm_eq`** | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `cayley_ellipsoid_vec_norm_eq` | `[propext, Quot.sound]` |
| `EllipsoidAndC3` | `m4_reduced_ellipsoid_int` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `m4_of_reduced_ellipsoid` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `conjecture5_m4_cayley_lift` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture5_m4_nondiagonal_family`** | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `conjecture5_cayley_lift_general` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`m5_orthogonal_sphere_int`** | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `m5_of_orthogonal_cone` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | `m5_sphere_exists` | `[propext, Classical.choice, Quot.sound]` |
| `EllipsoidAndC3` | **`conjecture5_m5_euler_lift`** | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | `conjecture1_pos_density_23` | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | `conjecture1_pos_density_25` | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | `conjecture1_pos_density_29` | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | `conjecture1_pos_density_37` | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | `conjecture1_pos_density_41` | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | `conjecture1_pos_density_47` | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | `conjecture1_pos_density_59` | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | **`conjecture1_of_dvd_union_one_percent`** | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | `conjecture5_m3_of_dvd_union_one_percent` | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | **`conjecture1_bonf2_gt_one_percent`** | `[propext, Classical.choice, Quot.sound]` |
| `OnePercentDensity` | **`conjecture3_le_100`** | `[propext, Classical.choice, Quot.sound]` |
| `M5PositiveDensity` | **`conjecture5_m5_pos_density_299`** | `[propext, Classical.choice, Quot.sound]` |
| `M5PositiveDensity` | `conjecture4_m5_pos_density_299` | `[propext, Classical.choice, Quot.sound]` |
| `M5PositiveDensity` | `conjecture2_m5_pos_density_299` | `[propext, Classical.choice, Quot.sound]` |
| `DicksonRegular2510` | `genus_2_5_10_represents_diag` | `[propext, Classical.choice, Quot.sound]` |
| `DicksonRegular2510` | **`dickson_2_5_10_of_mod_40`** | `[propext, Classical.choice, Quot.sound]` |
| `M4PositiveDensity` | `m4_regular_ellipsoid_int` | `[propext, Classical.choice, Quot.sound]` |
| `M4PositiveDensity` | `m4_of_regular_cone` | `[propext, Classical.choice, Quot.sound]` |
| `M4PositiveDensity` | **`conjecture5_m4_pos_density_1309`** | `[propext, Classical.choice, Quot.sound]` |
| `M4PositiveDensity` | `conjecture4_m4_pos_density_1309` | `[propext, Classical.choice, Quot.sound]` |
| `M4PositiveDensity` | `conjecture2_m4_pos_density_1309` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M5Complete` | `poly9_add_poly10_surj_mod_89401` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M5Complete` | **`conjecture2_m5_all_nat`** | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M5Complete` | **`pell_orthogonal_sphere_identity`** | `[propext, Quot.sound]` |
| `Conjecture2M5Complete` | `m7_orthogonal_sphere_int` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M5Complete` | `m7_sphere_exists` | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalkCore` | `m3_of_two_wall_cone` | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalkCore` | `SplitWalk5713.tangent_line_sound` | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalk5713` | **`conjecture5_m3_split_5_7_13`** | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalk5713` | **`conjecture1_split_5_7_13`** | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalk5713` | **`conjecture1_infinitely_many_primes`** | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2AllLargeM` | `symmetric_pairing_pair` | `[propext, Quot.sound]` |
| `Conjecture2AllLargeM` | `conjecture2_large_ge_13` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2AllLargeM` | `conjecture2_all_m_ge_20` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2AllLargeM` | `conjecture2_all_m_ge_8` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2AllLargeM` | `conjecture2_m5_and_all_ge_8` | `[propext, Classical.choice, Quot.sound]` |
| `RegularForm123` | `genus_1_2_3_represents_diag` | `[propext, Classical.choice, Quot.sound]` |
| `RegularForm123` | **`regular_1_2_3_of_mod_24`** | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M6M7Complete` | `subtriple_8_10_11_pos_density_11951` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M6M7Complete` | `poly9_add_poly12_surj_mod_142826401` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M6M7Complete` | `conjecture2_m6_all_nat` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M6M7Complete` | `conjecture2_m7_all_nat` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M6M7Complete` | `conjecture2_all_m_ge_5` | `[propext, Classical.choice, Quot.sound]` |
| `RegularForm123_ThreeMulOdd` | `regular_1_2_3_of_three_mul_odd` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M4Complete` | `subtriple_5_6_8_pos_density_125` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M4Complete` | `poly7_surj_mod_15625` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M4Complete` | `conjecture2_m4_all_nat` | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M4Complete` | **`conjecture2_all_m_ge_4`** | `[propext, Classical.choice, Quot.sound]` |
| `Conjecture2M4Complete` | **`conjecture2_iff_conjecture1`** | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalk513_7_29_37_41` | `conjecture5_m3_split_5_13_killers_7_29_37_41` | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalk513_7_29_37_41` | **`conjecture1_split_5_13_killers_7_29_37_41`** | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalk513_7_29_37_41` | `conjecture2_m3_split_5_13_killers_7_29_37_41` | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalk513_7_29_37_41` | **`conjecture1_split_5_13_nat_density`** | `[propext, Classical.choice, Quot.sound]` |
| `SplitWalk513_7_29_37_41` | **`conjecture1_split_5_13_prime_density`** | `[propext, Classical.choice, Quot.sound]` |

---

## 15. Computational Verification (Python & Google Colab) / 计算验证

- **Local `pytest -v scripts/verify_witnesses.py`:** **`12 passed`** (verifies smoke witnesses, Phase 2–11 certificates, Phase 5 matrix orthogonality & `0.34733%` exact rational density, Phase 6 chain/ellipsoid/sphere invariants, Phase 7c `m = 4` `D = 1309` cover schema, Phase 8 `{5, 7, 13}` certificate schema, Phase 9B `D = 11,951` `(8, 10, 11)` cover schema, Phase 10 `D = 125` `(5, 6, 8)` cover schema, and Phase 11 `{5, 13}` + `{7, 29, 37, 41}` certificate schema).
- **Phase 11 Certificate (`phase11_split_walk_513.json`, `30,712` B, `37.03 s`):** `{5, 13}` `4tri` mod-36 base (`W_4 = 1,270/1,365`, `5,080` slots / `4,068` zero-`R₃`, `110,685` m12 + `3,942` r3 mats across `13` shards), 4-hop avalanche (`W* = 1,351/1,365`, `hops = [40, 25, 10, 6]`, `B_14 = 14`), killer primes `{7, 29, 37, 41}` (`28,378` triples, `28,353` decoupled, `25` non-decoupled = `50` Farkas certs + `5` Wave-1 `it1`, `surv = 0`), exact densities `37,452 / 219,965 ≈ 17.0263%` of `ℕ` and `15 / 64 = 23.4375%` of coprime/prime `6n + 1`, and `10,000 / 10,000` qualifying primes (`max_n = 182,401`, `max_prime = 1,094,407`, `0` failures).
- **Phase 10 Certificate (`phase10_m4_c2_recon.json`, `46,236` B, `2.559 s`):** subtriple `(5, 6, 8)` with free variable `p₇` mapped onto `U² + 2W² + 3V² = 6N + 3`; `D = 125` (`D² = 15,625`, `c₀ = 7,812`, `threshold_n = 610,257,816`), `16tri` cover (`128` matrices = `[8] × 16`, `96` non-radical CRT classes, `primitive_rep_counts = {d5: 6, d25: 30, d125: 150}`), `5,001/5,001` real-seed checks (`0` failures), `499/499` unified Ankeny `3m₀` checks (`0` failures), `p₇` bijections mod `5², 5⁴, 5⁶`, and base-witness bounds `[1,118..79,239]` (`78,122` entries, `max_x = 230`, `max_y = 199`, `max_w = 29`, `8` small exceptions).
- **Phase 9B Certificate (`phase9b_m67_recon.json`, `24,633` B, `3.937 s`):** Candidate A (`(8, 9, 10)` sphere, `258,048` CRT classes, `768` mat/cone lower bound) was ruled out in favor of Candidate B (`(8, 10, 11)` ellipsoid `X² + 2Y² + 3Z² = 144n + 227`, `288 = 16 × 18` CRT classes): `D = 11,951 = 17 × 19 × 37` `4tri` cover (`[24, 24, 24, 24]` = `96` matrices, `0/10,000` empirical failures), `500/500` Ankeny `det = 6` + mod-3 invariant checks, and smooth Hensel lifting for `p₉ + p₁₂` at `q ∈ {17, 19, 37}`.
- **Phase 8 & 8A/8B Certificates:**
  - `phase8_split_walk_5713.json` (`377,652` B): `{5, 7, 13}` `38,220 / 38,220` closure (`W₄ = 391`, Layer 2 `→ 409`, Layer 3 `→ 420`) and `10,000 / 10,000` qualifying primes `6n + 1` (`0` failures).
  - `phase8a_split_expand_recon.json` (`15,497` B, `167.14 s`): Route A1 (`{5, 13}` `4tri`, `1,351 / 1,365`), `{5, 11, 13}`, and Route A2 (`{13, 17}`, `~50.2 min` CI projection) read-only diagnostics.
  - `colab_phase8b_m4_complete.json` (`32,229` B, `21.99 s`): `O(2, 5, 10; p)` Hecke operator audit (`p ∈ {3, 7, 11, 13, 17, 19, 23, 37, 41, 43}`), phantom census (`7` nonneg / `31` interior), and `8`-vs-`48` symmetry-deficit pivot diagnostics.
- **Phase 7 Reconnaissance Certificates:**
  - `colab_phase7_recon.json` (`10.89 s`): `L13` zero-recursion Bonferroni lower bound `1.01318%` (`1,047` matrices, `0` failures over `k ≤ 10,000`); `conjecture3` witnesses `k ∈ [1..100]` (`max_n = 14,696`).
  - `colab_phase7b_m5_probe.json` (`4.01 s`): `m = 5` `d = 299` `4tri` cover (`[97, 98, 97, 96]` = `388` matrices, `0` empirical failures over `k ≤ 10,000`).
  - `colab_phase7c_m4_probe.json` (`16.38 s`): `m = 4` regular ellipsoid `2X² + 5Y² + 10Z²`, full `O(2, 5, 10)` `8tri` cover at `Δ = 1309` (`140` matrices, `384/384` classes, `0` empirical failures over `k ≤ 10,000`).
  - `colab_phase8_mysteries.json`: local obstruction scan for `conjecture5` across `m, q ∈ [2, 120]` (`0` obstructed `m` found — **caveat:** single-modulus congruence obstructions only, correctly finding none at `m = 33`, whereas the Lean 4 disproof at `m = 33` relies on an inert-prime odd-multiplicity obstruction on `v² + 2u²` norms), split-prime `m = 3` probe, and `conjecture4` `9/8 m²` boundary diagnostics.
- **Phase 6 Colab Reconnaissance (`certificates/colab_phase6_recon.json`, `5.947 s`):**
  - Probe 1 (`1.011 s`): 291-node universal Cauchy chain `(0,0) → (145,36)`, `0` small-`m` failures (`m ∈ [3..50]`), `0 / 290,551` large-`n` failures (`m ∈ [3..60]`).
  - Probe 2 (`4.55 s`): `m = 4` reduced ellipsoid `5u₁²+15v₂²+3u₃²=120(n-r)+47`, `d = 61` lift; `m = 5` sphere bijection `0 / 1,550,036` failures (`n ≤ 50,000`), `d = 11` Euler lift, mod-60 coverage (`d=11: 1,088/8,640`, `d=19: 2,748`, `d=29: 3,592`, `d=31: 2,328`, `d=41: 3,298`, `d=49: 4,374`, `d=59: 4,290`).
  - Probe 3 (`0.38 s`): `conjecture3` witnesses `k ∈ [1..30]` (`max_n = 1,046`) and `k ∈ [1..50]` (`max_n = 3,557`); `conjecture5` largest exceptions in `[0, 20000]` for `m ∈ [3..20]` (`m=3: -1`, `m=4: 186`, `m=5: 7,643`, `m=6: 2,997`, `m=7: 3,828`, `m=8: 8,518`, `m=9: 8,371`).
- **Phases 1–4 Colab runs:** **27,000,017** $(m,n)$ pairs (`0` counterexamples, `4.16 s`); `N_tri(m) = 2m+1` for `m ∈ [3,50]` (`1.63 s`); Phase 3 `7,140` triples (`0` violations, `1.693 s`); Phase 4 `9,667,737` sphere checks + `295,059` square-divisor triples (`0` failures, `41.198 s`).

### Phase 5 Colab Probe 1 & Probe 2 (`certificates/colab_phase5_multilayer_recon.json`, `10.184 s`)

- **Probe 1 (`4.406 s`, `m ∈ [3, 120]`):**
  - `R₃` orthogonal balancing: `1,470` triples ($Q \in [3,360], Q \not\equiv 2 \pmod 3$), **`0` strict failures**, `max_spread_ratio = 1.0`, `min_r3_ok_over_m_ge_12 = 1.8378`.
  - Skew/neighbor audit: `70` skew layers in `2m`, `5` consecutive skew pairs, confirming the naive neighbor inequality fails (`29` balanced / `13` max-spread).
  - Multi-layer canonical union: **`0` gaps under `1.5*m²` and `2.0*m²`** (`min_ratio = 2.0001`), tight `r ≤ m - 4` union clears `2.0259 * m²` through `m = 120`; sharpened tower `4 * m * (m / 8)^(2^t)` passes `t ∈ [0..5]`.
- **Probe 2 (`5.773 s`):**
  - Scanned `{25, 29, 31, 37, 41, 43, 53}` and `{55, 65, 77, 85, 91, 95, 115, 119}` across 0/2/4-way Weyl splits. The 8 composites + `{49, 35}` alone reached `0.24195%` (below `0.25%`); adding the compact primes `{31, 43, 53}` plus `{55}` pushed exact union density to **`65409522221 / 18832103971373 ≈ 0.34733%`** (`0` empirical failures across `k ∈ [0, 10,000]`).

| $m$ | Union First Gap | Ratio $/m^2$ | Tight Cov. (`r ≤ m-4`) | Tight $/m^2$ |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 309 | 2.1458 | 328 | 2.2778 |
| 20 | 837 | 2.0925 | 865 | 2.1625 |
| 40 | 3,277 | 2.0481 | 3,330 | 2.0812 |
| 80 | 12,957 | 2.0245 | 13,052 | 2.0394 |
| 120 | 29,037 | 2.0165 | 29,173 | 2.0259 |

---

## 16. Related Work, Limitations & Open Problems / 相关工作、局限性与未解问题

**English.** Zhi-Wei Sun [2, 11] posed Conjectures 1–5 in OEIS A160324 (tracked in `google-deepmind/formal-conjectures` [3]); notably, Sun's 2009 paper `arXiv:0905.0635` [11] already proved the $m = 3$ case when negative/generalized indices are allowed. Prior merged Lean 4 formalizations in `lefttosolve2/open-math-agents` [12] cover: the **disproof of Conjecture 5 at `m = 33`** (polygonal orders `34, 35, 36`; PR `#15250`, merged Nov 28, 2026; upstream `google-deepmind/formal-conjectures#10965`, approved Dec 23, 2026); **Conjecture 2 for `m ≥ 4` and reduction to `m = 3`** (PRs `#95512` Nov 30, `#110705`, `#239245`, `#110140`, `#16279`, and `#27384` through Dec 10, 2026); **Conjecture 1** positive-density walks (`#288559` `23/35` on Dec 15, `#409735` `371/455` on Dec 30, 2026); and an open Conjecture 4 PR (`#292832`). Additional prior work includes Yi Yu's symmetric-pairing preprint (`Zenodo 24769126`, Dec 3, 2026, covering `m ≥ 22` and `m² + m` for Conjecture 4) [5] and `Ranbaixin/a160324-square-divisors` [6] (all square divisors `d > 1`, `≈ 8.8%` of `ℕ`).

All 157 audited theorems in our repository [7] are kernel-checked in Lean 4 atop Mathlib4 [4], Ankeny's lattice method [1], Nathanson's (1987) [10] proof of Cauchy's theorem, and Dickson's ternary quadratic form theory [8]. Our `conjecture2_all_m_ge_4` and `conjecture2_iff_conjecture1` provide an **independent Lean 4 formal proof** with zero `sorry`, zero `native_decide`, and standard axioms only (the dependence on real and complex analysis is described below). Conjecture 1 holds unconditionally here on **`37,452/219,965 ≈ 17.0263%` of `ℕ`** (**`15/64 = 23.4375%`** of coprime/prime classes `6n + 1`, plus infinitely many primes via `conjecture1_infinitely_many_primes`). Unrestricted Conjectures 1, 2 (order **`m = 3`**), 3, and 4 remain open; unrestricted Conjecture 5 is disproved at `m = 33`, while our `m = 3, 4, 5` positive-density progressions remain valid partial results. The earlier `v5.0.0` Palomar submission was withdrawn and `google-deepmind/formal-conjectures#12029` closed; this repository is archived independently on GitHub and Zenodo (Concept DOI `10.5281/zenodo.25709353`). Future work: (1) maintaining the standalone classical Lake/Reservoir package `ClassicalNumberTheory` [9] (`v0.2.1`, `4,280` LF lines, `7` modules including `RegularForm123`, Concept DOI `https://doi.org/10.5281/zenodo.25778091`); (2) studying the remaining order **`m = 3`** of Conjecture 2 (equivalently Conjecture 1, `x² + p₅(y) + p₆(z)`); and (3) extending verified partial bounds for Conjecture 4.

**Classical foundation theorems.** The classical theorems bundled here have earlier formalizations, separate from the work on the A160324 conjectures cited above. The three-square and polygonal number theorems were formalized in Isabelle/HOL [13] and in Lean 4 [14, 15]; `lefttosolve2/open-math-agents` PR `#211303` [16] proves the sufficiency direction of the three-square theorem. Full characterizations of `X² + 2Y² + 3Z²` were given in Lean 4 by Kitamura [17] and by Kominers [19]; PRs `#342411` and `#334339` [16] prove regularity of 95 diagonal forms of Jones and Pall, including `X² + 2Y² + 3Z²` and `2X² + 5Y² + 10Z²` (the final statement of `#342411` uses 90 of them); and `atlas-lean` PR `#32145` [18] treats the related forms `X² + Y² + 2Z²` and `X² + 2Y² + 2Z²`. For the two forms studied here we prove only the congruence classes stated above.

**Analytic dependencies.** A trace of the compiled proof terms shows that the 3D Hermite and genus-reduction lemmas (`genus_2_5_10_represents_diag`, `genus_1_2_3_represents_diag`) do not use real analysis. The representation theorems `dickson_2_5_10_of_mod_40`, `regular_1_2_3_of_mod_24`, and `regular_1_2_3_of_three_mul_odd` use Mathlib's Dirichlet theorem and through it real and complex analysis. `gauss_eureka`, `legendre_sum_three_squares_iff`, and `cauchy_polygonal_number_theorem` also use Minkowski's theorem, and `conjecture2_all_m_ge_4`, `conjecture2_iff_conjecture1`, and the Conjecture 1 walk theorems inherit both. The soundness lemmas of the walk itself reach the real numbers only through Mathlib's norm on `ℤ`.

**简体中文。** 孙智伟 [2, 11] 在 OEIS A160324 中提出猜想 1–5（收录于 `formal-conjectures` [3]）；其 2009 年论文 `arXiv:0905.0635` [11] 已证毕允许负指标/广义指标时的 `m = 3` 情形。`lefttosolve2/open-math-agents` [12] 中已合并的 Lean 4 先行结果包括：**猜想 5 在 `m = 33` 处的证伪**（PR `#15250`，2026 年 11 月 28 日；上游 `formal-conjectures#10965`，12 月 23 日批准）、**猜想 2（`m ≥ 4` 与约简至 `m = 3`）**（PR `#95512`、`#110705`、`#239245`、`#110140`、`#16279`、`#27384`，至 12 月 10 日）、**猜想 1** 正密度结果（`#288559` `23/35`，12 月 15 日；`#409735` `371/455`，12 月 30 日）及开放的猜想 4 PR `#292832`。其他相关工作包括 Yi Yu 的对称配对预印本（`Zenodo 24769126`，2026 年 12 月 3 日，`m ≥ 22` 与猜想 4 的 `m² + m` 界）[5] 及 `Ranbaixin/a160324-square-divisors` [6]（全部平方因子 `d > 1`，约占 `ℕ` 的 `8.8%`）。

本仓库 [7] 全部 157 个审计定理均通过 Lean 4 内核检验，构建于 Mathlib4 [4]、Ankeny [1]、Nathanson（1987）[10] 与 Dickson [8] 之上。我们的 `conjecture2_all_m_ge_4` 与 `conjecture2_iff_conjecture1` 构成**独立的 Lean 4 形式化证明**（零 `sorry`、零 `native_decide`、仅依赖标准公理；对实分析与复分析的依赖见下文）。一般情形的猜想 1、猜想 2（仅剩 `m = 3`）、猜想 3 与猜想 4 仍为开放问题；猜想 5 已于 `m = 33` 处证伪，本文 `m = 3, 4, 5` 正密度结果依然有效。早期 `v5.0.0` Palomar 提交已撤回且 `formal-conjectures#12029` 已关闭，本仓库作为独立 GitHub/Zenodo 成果归档（Concept DOI `10.5281/zenodo.25709353`）。去重后的经典定理已发布为独立库 `ClassicalNumberTheory` [9]（`v0.2.1`，`4,280` 行，7 个模块含 `RegularForm123`，Concept DOI `https://doi.org/10.5281/zenodo.25778091`）。

**经典基础定理的先行工作。** 本仓库所含经典定理此前已有形式化，与上文所引 A160324 猜想方面的工作分属不同内容。三平方和定理与多边形数定理已有 Isabelle/HOL [13] 与 Lean 4 [14, 15] 形式化；`lefttosolve2/open-math-agents` PR `#211303` [16] 证明了三平方和定理的充分性方向。`X² + 2Y² + 3Z²` 的完整刻画已由 Kitamura [17] 与 Kominers [19] 在 Lean 4 中给出；PR `#342411` 与 `#334339` [16] 证明了 Jones 与 Pall 的 95 个对角型的正则性，包括 `X² + 2Y² + 3Z²` 与 `2X² + 5Y² + 10Z²`（`#342411` 的最终命题使用其中 90 个）；`atlas-lean` PR `#32145` [18] 处理相关的 `X² + Y² + 2Z²` 与 `X² + 2Y² + 2Z²`。对本文研究的两个型，我们仅证明上述同余类情形。

**分析依赖。** 对已编译证明项的追踪表明，三维 Hermite 与属约化引理（`genus_2_5_10_represents_diag`、`genus_1_2_3_represents_diag`）不使用实分析；表示定理 `dickson_2_5_10_of_mod_40`、`regular_1_2_3_of_mod_24` 与 `regular_1_2_3_of_three_mul_odd` 使用 Mathlib 的狄利克雷定理，因而依赖实分析与复分析。`gauss_eureka`、`legendre_sum_three_squares_iff` 与 `cauchy_polygonal_number_theorem` 还使用 Minkowski 定理；`conjecture2_all_m_ge_4`、`conjecture2_iff_conjecture1` 及猜想 1 的游走定理同时继承二者。游走本身的可靠性引理仅通过 Mathlib 在 `ℤ` 上的范数涉及实数。

---

## References / 参考文献

1. N. C. Ankeny, *Sums of three squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
2. Z.-W. Sun, *OEIS A160324*, On-Line Encyclopedia of Integer Sequences (2009). <https://oeis.org/A160324>
3. Google DeepMind, *formal-conjectures* (`FormalConjectures/OEIS/160324.lean`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`; pull request `#10965` on Conjecture 5 disproof, approved Dec 23, 2026, not yet merged; closed issue `#12029`). <https://github.com/google-deepmind/formal-conjectures>
4. The mathlib Community, *Mathlib4* (`v4.36.0` / `v4.38.0-rc2`). <https://github.com/leanprover-community/mathlib4>
5. Y. Yu, *Symmetric pairing and bounds for OEIS A160324*, Zenodo (Dec 3, 2026). <https://doi.org/10.5281/zenodo.24769126> (see also superquadratic preprint <https://doi.org/10.5281/zenodo.24803509>, AI-assisted, unformalized).
6. `Ranbaixin/a160324-square-divisors`, *Partial results on $m=3$ when $6n+1$ has a non-trivial square divisor* ($\approx 8.8\%$ of $\mathbb{N}$). <https://github.com/Ranbaixin/a160324-square-divisors>
7. J. Yong Kah Fai (`yongkahfai`), *Conjecture-A160324: Lean 4 formalization and verification artifacts* (`v10.1`, 2026). <https://github.com/yongkahfai/Conjecture-A160324> (Concept DOI: <https://doi.org/10.5281/zenodo.25709353>).
8. L. E. Dickson, *Modern Elementary Theory of Numbers*, University of Chicago Press (1939).
9. J. Yong Kah Fai (`yongkahfai`), *ClassicalNumberTheory: Lean 4 Formalizations of Gauss's Eureka, Legendre's Three-Square, Cauchy's Polygonal Number, and Ternary Quadratic Form Congruence-Class Representation Theorems* (`v0.2.1`, 2026). <https://github.com/yongkahfai/lean-classical-number-theory> (Concept DOI: <https://doi.org/10.5281/zenodo.25778091>).
10. M. B. Nathanson, *A short proof of Cauchy's polygonal number theorem*, Proc. Amer. Math. Soc. **99** (1987), 22–24.
11. Z.-W. Sun, *On universal sums of polygonal numbers*, Sci. China Math. 58 (2015), 1367–1396; arXiv:0905.0635 (2009). <https://arxiv.org/abs/0905.0635>
12. `lefttosolve2/open-math-agents`, *Lean 4 formalizations for OEIS A160324*: PR `#15250` (Conjecture 5 disproof at `m = 33`, Nov 28, 2026); PRs `#95512` (Nov 30), `#110705`, `#239245`, `#110140`, `#16279`, `#27384` (Conjecture 2 `m ≥ 4` and reduction, through Dec 10, 2026); PRs `#288559` (`23/35`, Dec 15, 2026) and `#409735` (`371/455`, Dec 30, 2026) (Conjecture 1); open PR `#292832` (Conjecture 4). <https://github.com/lefttosolve2/open-math-agents>
13. Archive of Formal Proofs (Isabelle/HOL), entries `Three_Squares` and `Polygonal_Number_Theorem`. <https://www.isa-afp.org/entries/Three_Squares.html>, <https://www.isa-afp.org/entries/Polygonal_Number_Theorem.html>
14. `arclabs561/geometry-of-numbers`, Lean 4 proofs of three-square and polygonal number results. <https://github.com/arclabs561/geometry-of-numbers>
15. J. P. Traverso Gianini, Lean 4 proof of the three-square theorem, Palomar Registry entry `PALOMAR-2026-11-07-000011`. <https://palomar-registry.org/entry?id=PALOMAR-2026-11-07-000011&version=1>
16. `lefttosolve2/open-math-agents`, Lean 4 proofs on classical ternary forms: PR `#211303` (three squares, sufficiency; Dec 6, 2026); PR `#342411` (Dec 23, 2026) and PR `#334339` (Dec 30, 2026) (regularity of 95 Jones–Pall forms). <https://github.com/lefttosolve2/open-math-agents>
17. K. Kitamura, `KitaKen1/lean-eval-conway-schneeberger-fifteen` (Aug 2, 2026). <https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen>
18. `facebookresearch/atlas-lean`, PR `#32145` (Dec 11, 2026). <https://github.com/facebookresearch/atlas-lean/pull/32145>
19. S. D. Kominers, *A Fibonacci Analogue of the Fifteen Theorem*, Hexagon 2611.00357 (Nov 2026). <https://hexagonmath.org/2611.00357v1> (Lean 4 code: <https://github.com/scduko/Fibonacci-Universality-Criterion>)
