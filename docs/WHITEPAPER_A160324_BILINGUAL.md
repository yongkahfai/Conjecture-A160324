# Formalizing OEIS A160324 Conjectures 1, 2, and 4 in Lean 4: From the Complete Legendre Three-Square Theorem to `0.347%` Positive Density and a Sharpened Quasi-Exponential Tower (`v4.0`)

# OEIS A160324 猜想 1、2 与 4 的 Lean 4 形式化证明：从完整勒让德三平方和定理到 `0.347%` 正密度与锐化准指数塔（`v4.0`）

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Date / 日期：** 2026-12-27  
**Version / 版本：** `v4.0` (Self-Contained Archival Monograph, Phases 1–5 complete)  
**Repository / 代码仓库：** <https://github.com/yongkahfai/Conjecture-A160324>  
**Upstream Target / 上游目标：** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`)  
**Languages / 语言：** Academic English + 简体中文（逐节对照）

---

## Abstract / 摘要

**English.** We present a self-contained, zero-`sorry`, zero-`native_decide`, default-`maxHeartbeats` Lean 4 formalization establishing the **complete Legendre three-square theorem**, **Gauss's Eureka theorem**, and unconditional polynomial, super-polynomial, positive-density, and unbounded results for **Zhi-Wei Sun's Conjectures 4, 2, and 1** from OEIS A160324 [2], matching `google-deepmind/formal-conjectures` [3] verbatim. All five `v3.1` proof modules remain byte-for-byte identical to `main` (`Target1` 355 lines, `GaussEureka` 1,010 lines, `Quadratic` 641 lines, `SuperQuadratic` 1,115 lines, `SquareDivisors` 1,959 lines; subtotal **5,080 lines** after Lean `v4.36.0` `module`-header porting). In **Phase 5 (`v4.0`)**, two new modules add **2,008 lines** (grand total **7,088 lines**, exact LF/`wc -l`, **79 `#print axioms`-audited theorems**):
1. **`proofs/LegendreThreeSquares.lean` (351 lines)** proves the remaining congruence classes $N \equiv 1,5 \pmod 8$ via a direct symmetric Ankeny Gram matrix (no prime-square descent), necessity for $4^a(8b+7)$ via 2-adic descent, and the full characterization **`legendre_sum_three_squares_iff`** ($N = x^2+y^2+z^2 \iff N \ne 4^a(8b+7)$). Combined with `GaussEureka.lean` and `sum_three_squares_of_two_mul_odd`, this yields the standalone, self-contained Mathlib4 PR candidate **`artifacts/SumThreeSquares_MathlibPR.lean` (1,564 lines)**.
2. **`proofs/OeisA160324_MultiLayer.lean` (1,657 lines)** proves: (a) universal $R_3$ orthogonal triangular balancing (`rot3_tri_balance`) and the multi-$Q$ neighbor bridge (`skew_layer_bridged_by_neighbors`), extending **`conjecture4`** unconditionally to **`n ≤ m * (m + 3)`** for all $m > 2$ (`conjecture4_beyond_quadratic_v4`, using the exact zero-remainder hole plug $p_{m+1}(a)+p_{m+2}(3)+p_{m+3}(0)$); (b) sharpened **`conjecture2`** bounds: **`conjecture2_cubic_sharpened`** ($\forall m \ge 14,\; n \le m^3$, **4× sharper** than $m^3/4$) and **`conjecture2_degree_tower_sharpened`** ($n \le 4m\lfloor m/8\rfloor^{2^t}$, **`8^(2^t - 1)×` stronger** than `v3.1`); and (c) a generic `Mod12Mat` rotation-cover engine yielding pure kernel-`decide` covers for $d \in \{31, 43, 53, 55\}$ combined with $\{49, 35\}$ (`conjecture1_of_dvd_union_phase5`), establishing exact rational union density **`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400`** (`conjecture1_union_density_gt_quarter_percent`, nearly **3×** `v3.1`'s `0.1216%`).
All 7 proof modules, the standalone Mathlib4 PR artifact, and `scripts/verify_witnesses.py` (`6 passed`) are automated via `.github/workflows/lean_ci.yml` and compile with `-DwarningAsError=true` using standard Lean axioms only.

**简体中文。** 本文呈现 **OEIS A160324** 猜想 4、2 与 1 的自包含归档版 Lean 4 形式化专著（`v4.0`），精确匹配 `google-deepmind/formal-conjectures` [3]，全程零 `sorry`、零 `native_decide`、默认 `maxHeartbeats`。全部五个 `v3.1` 核心模块相对 `main` 保持零字节改动（`Target1` 355 行、`GaussEureka` 1,010 行、`Quadratic` 641 行、`SuperQuadratic` 1,115 行、`SquareDivisors` 1,959 行；Lean `v4.36.0` `module` 端口后小计 **5,080 行**）。在**第五阶段（`v4.0`）**中，新增两个模块共 **2,008 行**（总计 **7,088 行**，精确 LF/`wc -l`，**79 个 `#print axioms` 审计定理**）：（1）**`proofs/LegendreThreeSquares.lean`（351 行）**通过直接对称 Ankeny Gram 矩阵证毕 $N\equiv 1,5\pmod 8$（无需素数平方下降），并通过 2-进下降证毕 $4^a(8b+7)$ 必要性，完整闭合**勒让德三平方和定理**（`legendre_sum_three_squares_iff`）；同时剥离导出独立的 Mathlib4 PR 候选文件 **`artifacts/SumThreeSquares_MathlibPR.lean`（1,564 行）**；（2）**`proofs/OeisA160324_MultiLayer.lean`（1,657 行）**证毕通用 $R_3$ 正交三角数平衡（`rot3_tri_balance`）、相邻非偏斜层桥接（`skew_layer_bridged_by_neighbors`），将 **`conjecture4`** 无条件推进至 **`n ≤ m * (m + 3)`**（`conjecture4_beyond_quadratic_v4`）；将 **`conjecture2`** 锐化至 **`conjecture2_cubic_sharpened`**（$\forall m\ge 14,\; n\le m^3$，强 **4 倍**）与 **`conjecture2_degree_tower_sharpened`**（$n\le 4m\lfloor m/8\rfloor^{2^t}$，强 **$8^{2^t-1}$ 倍**）；并建立泛型 `Mod12Mat` 旋转覆盖引擎，联合 $\{49,35,31,43,53,55\}$ 六模证毕孙智伟猜想 1 的精确有理并集密度 **`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400`**（近 `v3.1` 的 **3 倍**）。全部验证由 `.github/workflows/lean_ci.yml` 自动化，仅依赖标准 Lean 公理。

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

Writing $T_x = \mathrm{tri}(x) = x(x-1)/2$, Zhi-Wei Sun's conjectures (2009; OEIS A160324 [2]) ask whether:
- **Conjecture 1 (`conjecture1`, April 2009):** $\forall n \in \mathbb{N},\; 0 < a(n)$ (equivalently, $n = x^2 + p_5(y) + p_6(z)$).
- **Conjecture 2 (`conjecture2`, Aug 15 2009):** $\forall m > 2,\; \forall n \in \mathbb{N},\; \exists x : \mathrm{Fin}\,m \to \mathbb{N},\; n = \sum_{i=0}^{m-1} p_{m+i+1}(x_i)$.
- **Conjecture 4 (`conjecture4`, Aug 21 2009):** $\forall m > 2,\; \forall n \in \mathbb{N},\; \exists x_1, x_2, x_3, r \in \mathbb{N},\; r \le m-3 \land n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r$.

**简体中文。** `FormalConjectures/OEIS/160324.lean` [3] 定义了 0 起始的 $k$ 边形数 $p_k(x)=(k-2)T_x+x$ 与表示数序列 $a(n)$。当 $m=3$ 时 $r\le 0$，因此 `Conjecture4At 3 n` 与孙智伟猜想 1 完全等价。

> **Scope Boundary / 证明边界声明 (`v4.0`)**
> - **Formally proved (7 modules, 7,088 lines exact LF/`wc -l`, 79 audited theorems, zero `sorry`, zero `native_decide`, default `maxHeartbeats`):**
>   - **Complete Three-Squares Theorem (all 3 Legendre classes + necessity):** `legendre_sum_three_squares_iff` ($N = x^2+y^2+z^2 \iff N \ne 4^a(8b+7)$) and `gauss_eureka`, proved *from scratch* via Ankeny (1957) [1] and packaged standalone in `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines).
>   - **`conjecture4`:** unconditional for all $m > 2,\; n \le m(m+3)$ (`conjecture4_beyond_quadratic_v4`), explicit unbounded bands ($n \to \infty$), and positive asymptotic density $\approx 0.34733\%$ at $m = 3$.
>   - **`conjecture1` ($m=3$, `0 < a n`):** six kernel-`decide` progressions $\{49, 35, 31, 43, 53, 55\}$ yielding exact rational union density **`65409522221 / 18832103971373 ≈ 0.34733% > 1 / 400`** (zero lookup tables).
>   - **`conjecture2`:** unconditional **sharpened cubic** ($\forall m \ge 14,\; n \le m^3$), **quintic** ($\forall m \ge 40,\; n \le \lfloor m^5/32\rfloor$), and **sharpened super-polynomial tower** ($\forall t, m \ge \max(128, 16(4t+10)^2),\; n \le 4m\lfloor m/8\rfloor^{2^t}$), attaining quasi-exponential height $\exp(\Omega(\sqrt{m}\log m))$ when $t \asymp \sqrt{m}/16$.
> - **Not claimed / 尚未解决的部分:** Unrestricted `conjecture4` ($n > m(m+3)$), unrestricted `conjecture2` (fixed $m$, arbitrarily large $n$), and unrestricted `conjecture1` ($m = 3$ for large squarefree $6n+1$) remain **open research problems**.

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

## 5. Phase 3: 6-Perm Covering, Beyond-Quadratic `conjecture4`, & Cubic `conjecture2` / 第三阶段突破

**Source:** `proofs/OeisA160324_SuperQuadratic.lean` (`1,115` lines, byte-identical to `main`)

- **`canonical_covers_of_six_perm`:** for $d_1 = T_a - T_b$, $d_2 = T_b - T_c$, if $2\min(d_1,d_2) \le m-2$ and $|d_1-d_2| \le m-2$, all 6 permutations with `zCount` zero-flips cover $[\mathrm{Bmin}_m, \mathrm{Bmax}_m+(m-3)]$.
- **`tri_split_mod3` & `gauss_eureka_nonskew`:** exact mod-3 triangular splitting yields non-skew canonical triples for every $Q \ge 4$, proving **`conjecture4_beyond_quadratic`** ($\forall m > 2,\; n \le m(m+2)$).
- **`eureka_step_overlap_tight` & `conjecture2_cubic`:** tight overlap ($r \le m-4$ on $[2m+3, m(m-1)]$) yields **`conjecture2_cubic`** ($\forall m \ge 12,\; n \le \lfloor m^3/4 \rfloor$).
- **Unbounded ($n \to \infty$) families:** diagonal bands $[3mT_k+3k, 3mT_k+3k+(m-3)]$ plus three exact zero-remainder $m=3$ quadratic families ($9k^2+1$, $3k^2-k$, $9T_k+3k$).

**简体中文。** 第三阶段（1,115 行，相对 `main` 零改动）证明精确 6 置换覆盖判据、模 3 三角数分裂与非偏斜规范三元组、`conjecture4_beyond_quadratic`（$n\le m(m+2)$）、收紧重叠与三次界 `conjecture2_cubic`（$\forall m\ge 12, n\le \lfloor m^3/4\rfloor$），以及显式无界带与三个 $m=3$ 二次无穷族。

---

## 6. Phase 4: Square-Divisor Rotations, `conjecture1` Positive Density, & Degree Tower / 第四阶段突破

**Source:** `proofs/OeisA160324_SquareDivisors.lean` (`1,959` lines, byte-identical to `main`)

- **`m3_orthogonal_sphere_int`, `m3_of_orthogonal_cone`, & `sum_three_squares_of_two_mul_odd`:** exact $1/8$-sphere bijection $s^2+t^2+u^2 = 2(6n+1)$ and from-scratch Ankeny even-sphere theorem ($2M$ for all odd $M$).
- **Positive-density progressions (`d = 49, 35`):** `conjecture4_m3_pos_density_49` ($2401k+400$, 22 matrices, 0-split) and `conjecture4_m3_pos_density_35` ($1225k+204$, $19+17$ matrices, 2-way split), bridged directly to Sun's `conjecture1` (`conjecture1_pos_density_49`, `conjecture1_pos_density_35`, combined union density `73/60025 ≈ 0.1216%`).
- **`exists_remainder_dvd_sq`:** for odd $d$ coprime to $(m-1)m(m+1)$ and $m \ge d^2+2$, some $r \le m-3$ forces $d^2 \mid 8(m-1)m(m+1)(n-r)+C_m$.
- **Polygonal buffer-squaring engine:** `conjecture2_buffer_extend`, **`conjecture2_quintic`** ($\forall m \ge 40, n \le \lfloor m^5/32\rfloor$), and **`conjecture2_degree_tower`** ($m \ge \max(128, 16(4t+10)^2),\; n \le 32m\lfloor m/64\rfloor^{2^t}$), attaining quasi-exponential height $\exp(\Omega(\sqrt{m}\log m))$.

**简体中文。** 第四阶段（1,959 行，相对 `main` 零改动）建立 $m=3$ 正交八分球面双射与偶球面 Ankeny 定理，证毕 $d=49,35$ 两条正密度等差数列并直接桥接至猜想 1（并集密度约 `0.1216%`），证明一般 $m\ge d^2+2$ 的强迫平方因子引理 `exists_remainder_dvd_sq`，并构建缓冲平方引擎证毕五次界与超多项式倍次塔 `conjecture2_degree_tower`。

---

## 7. Phase 5 (`v4.0`): Complete Legendre Theorem, Multi-Layer Bounds, `0.347%` Density, & CI / 第五阶段突破

**Sources:** `proofs/LegendreThreeSquares.lean` (`351` lines) & `proofs/OeisA160324_MultiLayer.lean` (`1,657` lines); standalone artifact `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines)

### 7.1 Complete Legendre Three-Square Theorem & Standalone Mathlib4 PR Artifact / 完整勒让德三平方和定理

- **`sum_three_squares_of_mod_eight_eq_one_or_five`:** For $N \equiv 1,5 \pmod 8$ ($N = 1$ via $(1,0,0)$; for $N \ge 5$), CRT + Dirichlet's theorem select a prime $q > N$ with $q \equiv 1 \pmod 4$ (if $N \equiv 1 \pmod 8$) or $q \equiv 3 \pmod 4$ (if $N \equiv 5 \pmod 8$) and $2q \equiv -1 \pmod N$. Jacobi reciprocity yields $(-N/q) = 1$, constructing the **direct symmetric unimodular Gram matrix**
  $$A = \begin{pmatrix} N & 0 & 1 \\ 0 & 2q & b \\ 1 & b & c \end{pmatrix}, \qquad c = \frac{Nb^2 + 2q + 1}{2qN}, \qquad \det A = 1,$$
  with **no prime-square descent needed**, and `GaussEureka.unimodular_three_represents_sq` concludes immediately.
- **`not_sum_three_squares_of_four_pow_mul_eight_add_seven`:** Mod-8 square residues exclude $8b+7$, and 2-adic descent on $x^2+y^2+z^2 \equiv 0 \pmod 4$ extends necessity to all $4^a(8b+7)$.
- **`legendre_sum_three_squares_int_iff` & `legendre_sum_three_squares_iff`:** Combining all three congruence classes ($N \equiv 3 \pmod 8$ from `GaussEureka`, $2M$ for odd $M$ from `SquareDivisors`, and $N \equiv 1,5 \pmod 8$ from `LegendreThreeSquares`) plus 4-power factoring gives the full biconditional:
  $$(\exists x,y,z \in \mathbb{N},\; N = x^2 + y^2 + z^2) \iff \forall a, b \in \mathbb{N},\; N \ne 4^a(8b + 7).$$
- **Standalone Mathlib4 PR Candidate (`artifacts/SumThreeSquares_MathlibPR.lean`, `1,564` lines):** Extracts the complete Ankeny proof (`unimodular_two_exists_orthonormal`, `unimodular_three_represents_sq`, all three classes, full Legendre iff, and `gauss_eureka`) into a single self-contained file outside `lakefile.toml` with zero warnings under `-DwarningAsError=true` and standard axioms only.

**简体中文。** `LegendreThreeSquares.lean`（351 行）直接构造三阶对称幺模 Gram 矩阵（无需素数平方下降）证毕最后剩余同余类 $N\equiv 1,5\pmod 8$，结合 2-进下降证毕 $4^a(8b+7)$ 必要性，完整闭合勒让德三平方和定理 `legendre_sum_three_squares_iff`。全部基础与定理已剥离至独立自包含的 Mathlib4 PR 候选文件 `artifacts/SumThreeSquares_MathlibPR.lean`（1,564 行，不加入 `lakefile.toml`），在 `-DwarningAsError=true` 下零警告通过且仅依赖标准公理。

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

`.github/workflows/lean_ci.yml` automates on every push and PR: (1) comment-stripped forbidden-token audit across all 7 proof modules plus `artifacts/SumThreeSquares_MathlibPR.lean`; (2) `lake build` across all 7 proof libs, `Challenge`, and `Solution`; (3) standalone `lake env lean -DwarningAsError=true artifacts/SumThreeSquares_MathlibPR.lean`; (4) strict `-DwarningAsError=true` check on Phase 5 modules; (5) `#print axioms` audit rejecting `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler`; and (6) `pytest -v scripts/verify_witnesses.py`.

**简体中文。** `.github/workflows/lean_ci.yml` 自动执行禁用词审计、全部 7 个证明库与 `Challenge`/`Solution` 构建、独立 Mathlib4 PR 文件 `-DwarningAsError=true` 校验、公理审查以及 Python 证书测试。

---

## 8. Verification Engineering & Complete 79-Theorem Axiom Audit / 形式化验证与 79 个定理公理审计

`scripts/verify_lean.ps1` → **`ALL LEAN CHECKS PASSED.`** (7 modules, **7,088 lines exact LF/`wc -l`**, `-DwarningAsError=true`, zero forbidden tokens, zero warnings, `git diff main` empty across all 5 immutable `v3.1` proof modules and 6 Palomar/project files). Root `lake build` succeeded (`18,278` jobs), standalone `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines) passed `-DwarningAsError=true` (all 7 main theorems strictly in `[propext, Classical.choice, Quot.sound]`), and `lake env lean scripts/check_axioms.lean` exited `0` (`COUNT=79 BAD=0`).

**简体中文。** `scripts/verify_lean.ps1` 在全部 7 个模块（精确 LF/`wc -l` 共 **7,088 行**）上输出 `ALL LEAN CHECKS PASSED.`；全部 **79 个审计定理**均仅依赖 Lean 标准公理。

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

---

## 9. Computational Verification (Python & Google Colab) / 计算验证

- **Local `pytest -v scripts/verify_witnesses.py`:** **`6 passed in 0.28s`** (verifies smoke witnesses, Phase 2–4 certificates, and every Phase 5 matrix's `Rᵀ R = d² I₃`, ray positivity, `288/288` mod-12 coverage, exact rational inclusion-exclusion density `> 1/400`, and Probe 1 invariants).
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

## 10. Related Work, Limitations & Open Problems / 相关工作、局限性与未解问题

**English.** Zhi-Wei Sun [2] posed Conjectures 1, 2, and 4 in OEIS A160324, tracked in `google-deepmind/formal-conjectures` [3]. Related partial work includes Yu's AI-assisted, unformalized preprint [5] and `Ranbaixin/a160324-square-divisors` [6]. All theorems in our repository [7] are kernel-checked in Lean 4 atop Mathlib4 [4] and Ankeny's lattice method [1]. Future work: (1) upstreaming `artifacts/SumThreeSquares_MathlibPR.lean` to Mathlib4 [4]; (2) formalizing the full multi-layer canonical union toward $2m^2$ for `conjecture4` (empirically gap-free in Probe 1); (3) adding larger composite/prime rotation covers for `conjecture1`; and (4) constructing automorphs of $D_m$ for $m \ge 4$.

**简体中文。** 孙智伟 [2] 在 OEIS A160324 中提出猜想 1、2、4，由 `formal-conjectures` [3] 收录；相关工作包括 Yu 的预印本（AI 辅助、未形式化）[5] 与 `Ranbaixin/a160324-square-divisors` [6]。本仓库 [7] 全部定理均通过 Lean 4 内核检验。后续方向：（1）将 `artifacts/SumThreeSquares_MathlibPR.lean` 提交回馈 Mathlib4 [4]；（2）形式化表所示趋近 $2m^2$ 的多层并集覆盖机制；（3）继续扩大猜想 1 旋转覆盖模池；（4）为 $m\ge 4$ 构造对角椭球 $D_m$ 的整数自同构。

---

## References / 参考文献

1. N. C. Ankeny, *Sums of three squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
2. Z.-W. Sun, *OEIS A160324*, On-Line Encyclopedia of Integer Sequences (2009). <https://oeis.org/A160324>
3. Google DeepMind, *formal-conjectures* (`FormalConjectures/OEIS/160324.lean`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`). <https://github.com/google-deepmind/formal-conjectures>
4. The mathlib Community, *Mathlib4* (`v4.36.0` / `v4.38.0-rc2`). <https://github.com/leanprover-community/mathlib4>
5. Y. Yu, *Preprint on superquadratic bounds for OEIS A160324 Conjecture 4*, Zenodo (Dec 2026). <https://doi.org/10.5281/zenodo.24803509> (AI-assisted, unformalized).
6. `Ranbaixin/a160324-square-divisors`, *Partial results on $m=3$ when $6n+1$ has a non-trivial square divisor*. <https://github.com/Ranbaixin/a160324-square-divisors>
7. J. Yong Kah Fai (`yongkahfai`), *Conjecture-A160324: Lean 4 formalization and Colab verification artifacts* (2026). <https://github.com/yongkahfai/Conjecture-A160324>
