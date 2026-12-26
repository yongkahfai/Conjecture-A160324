# Formalizing OEIS A160324 Conjectures 4 and 2 in Lean 4: From Gauss's Eureka Theorem to the Quadratic & Cubic Regimes (`v2.0`)

# OEIS A160324 猜想 4 与猜想 2 的 Lean 4 形式化证明：从高斯尤里卡定理到二次与三次区间（`v2.0`）

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Date / 日期：** 2026-12-26  
**Version / 版本：** `v2.0` (Phases 1–3 complete)  
**Repository / 代码仓库：** <https://github.com/yongkahfai/Conjecture-A160324>  
**Upstream Target / 上游目标：** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`)  
**Languages / 语言：** Academic English + 简体中文（逐节对照）

---

## Abstract / 摘要

**English.** We present a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization establishing unconditional polynomial and unbounded results for **Zhi-Wei Sun's Conjecture 4 and Conjecture 2** from OEIS A160324, exactly matching the formal statements in `google-deepmind/formal-conjectures`. Because neither Gauss's Eureka theorem nor Legendre's three-square theorem is available in Mathlib4 (`v4.36.0` or `v4.38.0-rc2`), we first formalize **Gauss's Eureka theorem** from scratch in Lean 4 (`proofs/GaussEureka.lean`, 1,006 lines) following Ankeny's (1957) geometry-of-numbers proof. On this foundation, Phase 2 (`proofs/OeisA160324_Target1.lean`, 351 lines; `proofs/OeisA160324_Quadratic.lean`, 637 lines) proved the complete **quadratic regime** $0 \le n \le m(m+1)$ for all $m > 2$ for both conjectures. **New in `v2.0` (Phase 3, `proofs/OeisA160324_SuperQuadratic.lean`, 1,111 lines)** — leaving all Phase 1–2 `.lean` modules byte-for-byte untouched — we prove: (1) the **exact 6-permutation adjacent-spread covering theorem** (`canonical_covers_of_six_perm`), doubling the allowable spread to $2(m-2)$; (2) the **exact mod-3 triangular splitting identity** (`tri_split_mod3`), eliminating skewed $(a,0,0)$ witnesses and extending **`conjecture4` unconditionally to $n \le m(m+2)$** for all $m > 2$; (3) a **tightened cross-level overlap theorem** (`eureka_step_overlap_tight`) giving `conjecture4` with strict remainder budget $r \le m-4$ on $[2m+3, m(m-1)]$ for all $m \ge 5$; (4) an **unconditional cubic $\Omega(m^3)$ theorem for `conjecture2`** (`conjecture2_cubic_exact`, and corollary `conjecture2_cubic`: $\forall m \ge 12,\; \forall n \le \lfloor m^3/4 \rfloor$); and (5) **explicit unbounded ($n \to \infty$) infinite families** for both conjectures plus three exact quadratic families for $m = 3$. All **34 audited theorems** across 4 Lean modules compile cleanly with `-DwarningAsError=true` and depend solely on standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets). Computational checks pair exact Python witness verification (`pytest`: 4/4 passed) with live Google Colab Numba sieves checking **27,000,017** $(m, n)$ pairs (0 counterexamples) and Phase 3 reconnaissance across $m \in [4, 120]$ (**7,140** canonical triples verifying the exact 6-permutation criterion with **0 violations**). Finally, we state explicitly that the unrestricted conjectures ($n > m(m+2)$ for `conjecture4`, $n > m^3/4$ for `conjecture2`, and $m = 3$ for large squarefree $6n+1$) remain open problems in mathematics.

**简体中文。** 本文给出 **OEIS A160324** 中孙智伟**猜想 4 与猜想 2**（精确匹配 `google-deepmind/formal-conjectures` 的形式化陈述）的完整 Lean 4 形式化成果，全程零 `sorry`、零 `native_decide`。由于 Mathlib4（`v4.36.0` 与 `v4.38.0-rc2`）均未收录高斯尤里卡定理或勒让德三平方和定理，我们首先依据 Ankeny（1957）的几何数论证明，在 Lean 4 中**从零形式化了高斯尤里卡定理**（`proofs/GaussEureka.lean`，1,006 行）。在此基础上，第二阶段（`proofs/OeisA160324_Target1.lean`，351 行；`proofs/OeisA160324_Quadratic.lean`，637 行）无条件证明了对一切 $m > 2$ 的完整**二次区间** $0 \le n \le m(m+1)$。**本文 `v2.0` 新增第三阶段（`proofs/OeisA160324_SuperQuadratic.lean`，1,111 行）**，在保持第一、二阶段全部 `.lean` 文件零改动的前提下，无条件证明了：（1）**精确 6 置换相邻极差覆盖定理**（`canonical_covers_of_six_perm`），将可允许总极差翻倍至 $2(m-2)$；（2）**精确模 3 三角数分裂恒等式**（`tri_split_mod3`），消除偏斜 $(a,0,0)$ 见证并将 **`conjecture4` 推进至 $n \le m(m+2)$**；（3）**收紧的跨层级重叠不等式**（`eureka_step_overlap_tight`），在 $m \ge 5, n \in [2m+3, m(m-1)]$ 上给出更严余数界 $r \le m-4$；（4）**`conjecture2` 的无条件三次区间（$\Omega(m^3)$）定理**（`conjecture2_cubic_exact` 及推论 `conjecture2_cubic`：$\forall m \ge 12,\; \forall n \le \lfloor m^3/4 \rfloor$）；以及（5）面向 $n \to \infty$ 的**显式无界无穷族**与 $m = 3$ 的三个精确二次无穷族。全部 4 个 Lean 模块共 **34 个审计定理**均在 `-DwarningAsError=true` 下零警告零错误编译通过，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`（或其真子集）。计算验证包含任意精度 Python `int` 校验（`pytest` 4/4 通过）、Google Colab 深度筛法（**27,000,017** 个 $(m, n)$ 组合，**零反例**）以及第三阶段侦察（$m \in [4, 120]$，**7,140** 组三元组验证 6 置换充要条件，**0 违例**）。最后，我们明确说明无限制猜想（`conjecture4` 的 $n > m(m+2)$、`conjecture2` 的 $n > m^3/4$ 及 $m=3$ 大无平方因子 $6n+1$ 情形）仍为未解问题。

---

## 1. Introduction & Problem Statement / 引言与精确问题描述

### 1.1 Exact Formal Statement / 精确形式化陈述

**English.** For an integer $k \ge 3$ and $x \in \mathbb{N}$, the $x$-th $k$-gonal number (0-indexed) is defined in `FormalConjectures/OEIS/160324.lean` as:

```lean
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x
```

Setting $T_x := \mathrm{tri}(x) = x(x-1)/2$, we have $p_k(x) = (k-2)T_x + x$, with $p_k(0) = 0$, $p_k(1) = 1$, and $p_k(2) = k$. Zhi-Wei Sun's conjectures (August 21, 2009; OEIS A160324) ask:

- **Conjecture 4 (`OeisA160324.conjecture4`):** For every $m > 2$ and every $n \in \mathbb{N}$, there exist $x_1, x_2, x_3, r \in \mathbb{N}$ with $r \le m - 3$ such that
  $$n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r.$$
- **Conjecture 2 (`OeisA160324.conjecture2`):** For every $m > 2$ and every $n \in \mathbb{N}$, there exists $x : \mathrm{Fin}\,m \to \mathbb{N}$ such that
  $$n = \sum_{i=0}^{m-1} p_{m+i+1}(x_i).$$

**简体中文。** 对整数 $k \ge 3$ 与 $x \in \mathbb{N}$，`FormalConjectures/OEIS/160324.lean` 中第 $x$ 个 $k$-边形数（从 0 索引）定义为 $p_k(x) = (k-2)\cdot\frac{x(x-1)}{2} + x$。记三角数 $T_x = \mathrm{tri}(x) = x(x-1)/2$，则 $p_k(x) = (k-2)T_x + x$。孙智伟（2009 年 8 月 21 日，OEIS A160324）猜想 4 询问是否对所有 $m > 2, n \in \mathbb{N}$ 均存在 $r \le m-3$ 使 $n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r$；猜想 2 询问是否对所有 $m > 2, n \in \mathbb{N}$ 均存在 $x : \mathrm{Fin}\,m \to \mathbb{N}$ 使 $n = \sum_{i=0}^{m-1} p_{m+i+1}(x_i)$。

### 1.2 Scope & Honesty Declaration / 范围与严谨性声明

> **Scope Boundary / 证明边界声明**
>
> 1. **Formally proved (zero `sorry`, zero `native_decide`, standard Lean axioms only):**
>    - **Gauss's Eureka Theorem** (`GaussEureka.gauss_eureka`) and $N \equiv 3 \pmod 8$ of Legendre's three-square theorem (`GaussEureka.sum_three_squares_of_mod_eight_eq_three`), proved **from scratch** in Lean 4 (absent from Mathlib4 `v4.36.0` and `v4.38.0-rc2`).
>    - **`conjecture4` beyond quadratic:** $\forall m > 2,\; \forall n \le m(m+2)$ (`OeisA160324.conjecture4_beyond_quadratic`), extending Phase 2's $n \le m(m+1)$.
>    - **`conjecture2` cubic ($\Omega(m^3)$) regime:** $\forall m > 2,\; \forall n \le \max(m(m+1), p_{m+4}(m-4)+m(m-1))$ (`conjecture2_cubic_exact`), implying **$\forall m \ge 12,\; \forall n \le \lfloor m^3 / 4 \rfloor$** (`conjecture2_cubic`).
>    - **Unbounded infinite families ($n \to \infty$):** `conjecture4_infinite_bands`, `conjecture2_infinite_bands`, `conjecture4_unbounded`, `conjecture2_unbounded`, and three exact zero-remainder $m = 3$ quadratic families (`9k^2 + 1`, `3k^2 - k`, `9 T_k + 3k`).
> 2. **Not claimed / 尚未解决的部分:**
>    - Unrestricted `conjecture4` ($n > m(m+2)$), unrestricted `conjecture2` ($n > m^3/4$), and the $m = 3$ case for large squarefree $6n+1$ remain **open research problems** in mathematics.

---

## 2. Algebraic Reductions & Conjecture 2 Corollary / 代数约简与猜想 2 推论

**Source module / 对应模块：** `proofs/OeisA160324_Target1.lean` (351 lines, unchanged since `v1.0`)

- **Theorem 2.1 (`three_polygonal_decomp`):** Over $\mathbb{N}$ (no subtraction truncation),
  $$p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) = (m - 1)(T_{x_1} + T_{x_2} + T_{x_3}) + (T_{x_2} + 2T_{x_3}) + (x_1 + x_2 + x_3).$$
- **Theorem 2.2 (`completing_the_square_int`, `weighted_three_squares_int`):** $8(k-2)p_k(x)+(k-4)^2=(2(k-2)x-(k-4))^2$ in $\mathbb{Z}$, yielding the weighted ternary sum-of-squares identity for $(a,b,c)=(m-1,m,m+1)$.
- **Lemmas 2.3–2.4 (`overlap_covers_interval`, `overlap_covers_all_residues`):** Two windows of width $m-2$ separated by $\le m-2$ cover a contiguous interval; if separated by $[1, m-2]$, they cover all residue classes mod $m-1$.
- **Theorem 2.5 (`conjecture4_le_two_mul`, `conjecture4_m3_le_40`, `conjecture4_m4_le_40`):** Unconditional sharp linear bound $n \le 2m$ (matching ordered gap $N_{\mathrm{tri}}(m)=2m+1$), plus kernel `decide` lookup certificates for $m \in \{3, 4\}, n \le 40$ (axioms: `[propext]` only).
- **Theorem 2.6 (`conjecture2At_of_conjecture4At`):** Formal reduction `Conjecture4At m n → Conjecture2At m n` by assigning $r$ trailing coordinates to $1$ and $m-3-r$ to $0$.

**简体中文。** 本模块完全在 $\mathbb{N}$ 上建立精确分解、完成配方恒等式、余数窗口重叠引理、锐利线性界 $n \le 2m$、$m=3,4$（$n\le 40$）内核 `decide` 证书以及 `conjecture4 → conjecture2` 形式化蕴含关系。

---

## 3. From-Scratch Proof of Gauss's Eureka Theorem / 高斯尤里卡定理从零形式化

**Source module / 对应模块：** `proofs/GaussEureka.lean` (1,006 lines, unchanged since `v1.0`)

**English.** Following Ankeny (1957), we formalize Gauss's Eureka theorem in five modular stages: (1) `unimodular_two_exists_orthonormal` (strong induction on $2(B_{00}+B_{11}) + \mathbf{1}_{B_{00}>B_{11}}$ reducing any positive-definite symmetric $B \in M_2(\mathbb{Z})$ with $\det B = 1$ to $I_2$); (2) `unimodular_three_exists_unit` (Minkowski's convex body theorem on $B(0,r) \subset \mathbb{R}^3$ with $\frac{4}{3}\pi r^3 > 8$ yielding a vector of norm $1$); (3) `unimodular_three_represents_sq` (PID orthogonal complement splitting over $\mathbb{Z}$ reducing $A$ to $I_3$); (4) `sum_three_squares_of_mod_eight_eq_three_squarefree` (CRT + Dirichlet's theorem on primes in AP + Jacobi reciprocity constructing an explicit $3\times 3$ unimodular Gram matrix with $A_{00} = m$ for squarefree $m \equiv 3 \pmod 8$); and (5) `sum_three_squares_of_mod_eight_eq_three` and `gauss_eureka` (odd prime square-factor descent and specialization $N = 8Q+3$).

**简体中文。** 按 Ankeny（1957）的经典几何数论证明，分五步从零形式化：二维幺模二次型约化、三维欧氏球闵可夫斯基凸体定理、主理想整环 $\mathbb{Z}$ 上的正交分裂、利用中国剩余定理与狄利克雷素数定理及雅可比互反律构造无平方因子 $m\equiv 3\pmod 8$ 的幺模 Gram 矩阵，最后经奇素数平方因子下降并代入 $N=8Q+3$ 证毕 `gauss_eureka`。

---

## 4. Complete Quadratic Regime ($n \le m(m+1)$) / 完整二次区间的证明

**Source module / 对应模块：** `proofs/OeisA160324_Quadratic.lean` (637 lines, unchanged since `v1.0`)

**English.** Canonicalizing Eureka triples (`gauss_eureka_canonical`: $a \ge b \ge c$, $a,b,c \ne 1$) with `zCount` zeros defines $\mathrm{Bmin}_m(a,b,c) = (m-1)Q + (T_b + 2T_c) + S$ and $\mathrm{Bmax}_m(a,b,c) = (m-1)Q + (T_b + 2T_a) + S + z$. The 4-permutation stitching lemma (`canonical_covers_of_spread_le`, requiring $T_a - T_c \le m-2$), explicit boundary handling for $(a,0,0)$ and $(a,2,0)$ (`canonical_covers_upto_quad`), the **unbounded cross-level polynomial overlap theorem** (`eureka_step_overlap`, proving $\mathrm{Bmin}_m(Q+1) \le \mathrm{Bmax}_m(Q) + (m-2)$ for **all** $Q \ge 3$ and any canonical witnesses via kernel `decide` for $Q \le 8$ and `f_sq_lower` / `g_sq_upper` for $Q \ge 9$), and the base bridge $[0, 3m+3]$ (`conjecture4_le_three_mul_add_three`) combine to yield `conjecture4_quadratic` and `conjecture2_quadratic` for all $m > 2, n \le m(m+1)$.

**简体中文。** 规范化尤里卡三元组结合 4 置换窗口拼接（$T_a - T_c \le m-2$）、$(a,0,0)$ 与 $(a,2,0)$ 边界分类、对任意 $Q \ge 3$ 无上界成立的跨层级多项式重叠不等式 `eureka_step_overlap` 以及 $[0, 3m+3]$ 桥接引理，闭合了全部 $m > 2, n \le m(m+1)$ 上的 `conjecture4_quadratic` 与 `conjecture2_quadratic`。

---

## 5. Phase 3 Breakthrough: 6-Permutation Covering, Cubic `conjecture2`, & Unbounded Families / 第三阶段突破：6 置换覆盖、三次猜想 2 与无界无穷族

**Source module / 对应模块：** `proofs/OeisA160324_SuperQuadratic.lean` (1,111 lines, zero edits to Phases 1–2)

### 5.1 Exact 6-Permutation Adjacent-Spread Covering (`canonical_covers_of_six_perm`)

**English.** Let $d_1 = T_a - T_b \ge 0$ and $d_2 = T_b - T_c \ge 0$ for a canonical triple $(a \ge b \ge c)$. Ordering all 6 permutations by their offset $\delta(x_1, x_2, x_3) - (T_b + 2T_c) \in \{0, d_1, d_2, 2d_1+d_2, d_1+2d_2, 2d_1+2d_2\}$ yields maximum consecutive jump **identically equal to** $\max(2\min(d_1, d_2),\, |d_1 - d_2|)$ (confirmed across 7,140 triples with 0 violations on Colab):
- When $d_1 \le d_2$: order is $0 \le d_1 \le d_2 \le 2d_1+d_2 \le d_1+2d_2 \le 2d_1+2d_2$, with steps $(d_1, d_2-d_1, 2d_1, d_2-d_1, d_1)$.
- When $d_2 \le d_1$: order is $0 \le d_2 \le d_1 \le d_1+2d_2 \le 2d_1+d_2 \le 2d_1+2d_2$, with steps $(d_2, d_1-d_2, 2d_2, d_1-d_2, d_2)$.

Hence `canonical_covers_of_six_perm` covers $[\mathrm{Bmin}_m, \mathrm{Bmax}_m + m - 3]$ whenever $2\min(d_1, d_2) \le m-2$ and $|d_1 - d_2| \le m-2$, **doubling** the allowable total spread $T_a - T_c$ up to $2(m-2)$.

*Note:* The earlier draft heuristic $T_a - T_c \le \frac{3}{2}(m-2)$ alone does **not** imply $|d_1 - d_2| \le m-2$ when $d_1 = 0$ or $d_2 = 0$; the exact necessary-and-sufficient criterion proved here eliminates that gap.

**简体中文。** 记 $d_1 = T_a - T_b, d_2 = T_b - T_c$。按偏移排序全部 6 个置换后，最大相邻跳步精确等于 $\max(2\min(d_1, d_2), |d_1 - d_2|)$（已在 Colab 上经 7,140 组三元组零违例验证）。据此证明 `canonical_covers_of_six_perm`：只要满足 $2\min(d_1, d_2) \le m-2$ 且 $|d_1 - d_2| \le m-2$，即可无缝覆盖整个 $[\mathrm{Bmin}_m, \mathrm{Bmax}_m + m - 3]$，将允许总极差 $T_a - T_c$ 翻倍至 $2(m-2)$。

### 5.2 Mod-3 Triangular Splitting & Beyond-Quadratic `conjecture4`

**Theorem 5.1 (`tri_split_mod3`, `gauss_eureka_nonskew`).** For every $a \ge 4$, $T_a$ splits identically into three strictly smaller triangular numbers forming a non-skew canonical triple with spread $2(T_{a'} - T_{c'}) \le T_a$:
$$T_{3k} = T_{2k} + T_{2k} + T_{k+1}, \qquad T_{3k+1} = T_{2k+1} + T_{2k+1} + T_k, \qquad T_{3k+2} = T_{2k+2} + T_{2k+1} + T_{k+1}.$$
Thus every $Q \ge 4$ admits a non-skew canonical Eureka triple (`¬ (b = 0 ∧ c = 0)`). Combining `canonical_covers_of_six_perm`, the isolated $(m=7, Q=9, (4,3,0))$ bridge via $(3,4,1)$, the 9-triple $(a,2,0)$ chain, and the $(a,2,2)$ boundary proves **`conjecture4_beyond_quadratic`**:
$$\forall m > 2,\; \forall n \le m(m+2),\quad \mathrm{Conjecture4At}\,m\,n.$$

**简体中文。** 对一切 $a \ge 4$，`tri_split_mod3` 将 $T_a$ 精确拆分为三个更小的三角数且极差不超过 $T_a/2$，从而任何 $Q \ge 4$ 均存在非偏斜规范尤里卡表示（`gauss_eureka_nonskew`）。结合 6 置换覆盖定理及边界情形分类，无条件将 `conjecture4` 从 $m(m+1)$ 推进至 **$n \le m(m+2)$**（`conjecture4_beyond_quadratic`）。

### 5.3 Tightened Overlap (`r ≤ m - 4`) & Unconditional Cubic $\Omega(m^3)$ Regime for `conjecture2`

- **Theorem 5.2 (`eureka_step_overlap_tight`).** For all $m \ge 4$, all $Q \ge 3$, and any canonical triples for $Q$ and $Q+1$, $\mathrm{Bmin}_m(Q+1) \le \mathrm{Bmax}_m(Q) + (m - 3)$ (reduced to $S' + 3 \le (T_{a'} - T_{c'}) + f$, proved by kernel `decide` on `Fin 5` for $Q \le 8$ and refined quadratic bounds for $Q \ge 9$).
- **Theorem 5.3 (`conjecture4_tight_interval`).** For all $m \ge 5$ and all $n \in [2m+3,\, m(m-1)]$, `conjecture4` holds with the stricter remainder budget **$r \le m - 4$** (`Conjecture4TightAt m n`).
- **Theorem 5.4 (`conjecture2_cubic_exact`, `conjecture2_cubic`).** Reserving the 4th polygonal summand $p_{m+4}(x_3)$ in `conjecture2` via `x3 := Nat.findGreatest (fun x => p_{m+4}(x) + (2m + 3) ≤ n) (m - 4)` places $n - p_{m+4}(x_3)$ squarely inside $[2m+3, m(m-1)]$, proving unconditionally:
  $$\forall m > 2,\; \forall n \le \max\!\bigl(m(m+1),\; p_{m+4}(m-4) + m(m-1)\bigr),\quad \mathrm{Conjecture2At}\,m\,n,$$
  and the clean **cubic $\Omega(m^3)$ corollary**:
  $$\forall m \ge 12,\; \forall n \le \lfloor m^3 / 4 \rfloor,\quad \mathrm{Conjecture2At}\,m\,n.$$

**简体中文。** 收紧的跨层级重叠不等式 `eureka_step_overlap_tight` 将余数预算从 $m-3$ 压紧至 $m-4$，证明了对一切 $m \ge 5$ 与 $n \in [2m+3, m(m-1)]$ 均成立 `Conjecture4TightAt m n`。在猜想 2 中预留第四项 $p_{m+4}(x_3)$ 并通过 `Nat.findGreatest` 贪心选取最大 $x_3$，使余项严格落入 $[2m+3, m(m-1)]$，从而一举突破二次壁垒，无条件证明了 **`conjecture2` 在三次区间 $\Omega(m^3)$**（$\forall m \ge 12,\; n \le \lfloor m^3/4 \rfloor$）上成立！

### 5.4 Explicit Unbounded ($n \to \infty$) Infinite Families

- **`conjecture4_infinite_bands` & `conjecture2_infinite_bands`:** For all $m > 2$, $k \in \mathbb{N}$, and $n \in [3mT_k + 3k,\; 3mT_k + 3k + (m - 3)]$, both `Conjecture4At m n` and `Conjecture2At m n` hold (diagonal witness $(k, k, k)$).
- **`conjecture4_unbounded` & `conjecture2_unbounded`:** $\forall m > 2,\; \forall N \in \mathbb{N},\; \exists n \ge N$ satisfying both conjectures.
- **Exact zero-remainder $m = 3$ quadratic families:** `9k^2 + 1 = p_4(k+1) + p_5(0) + p_6(2k)`, `3k^2 - k = p_4(k) + p_5(0) + p_6(k)`, and `9T_k + 3k = p_4(k) + p_5(k) + p_6(k)`. *(Remark: $3k^2$ admits no linear witness family $(ak+b, ck+d, ek+f)$ since $a^2 + \frac{3}{2}c^2 + 2e^2 = 3$ forces $(a,c,e)=(1,0,1)$ whose linear term $2b+4f-1=0$ has no integer solution.)*

---

## 6. Verification Engineering & 34-Theorem `#print axioms` Audit / 形式化验证工程与公理审计

**Verification command:** `powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify_lean.ps1` → **`ALL LEAN CHECKS PASSED.`**
- `[1/4]` Comment-stripped forbidden-token scan (`sorry`, `admit`, `native_decide`, `decide +native`, `axiom`): **OK across all 4 modules.**
- `[2/4]` `lake build 'FormalConjectures.OEIS.«160324»'`: **18,863 jobs succeeded.**
- `[3/4]` All 4 modules compiled with `-DwarningAsError=true` to `proofs/.olean/*.olean`: **zero errors, zero warnings.**
- `[4/4]` Phase 1–2 non-regression: `git diff -- proofs/GaussEureka.lean proofs/OeisA160324_Target1.lean proofs/OeisA160324_Quadratic.lean` is **empty**.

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
| `SuperQuadratic` | **`conjecture4_beyond_quadratic`** ($n \le m(m+2)$) | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `eureka_step_overlap_tight` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_tight_interval` ($r \le m-4$) | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_cubic_exact` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | **`conjecture2_cubic`** ($\forall m \ge 12, n \le m^3/4$) | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_infinite_bands` | `[propext, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_infinite_bands` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_unbounded` | `[propext, Quot.sound]` |
| `SuperQuadratic` | `conjecture2_unbounded` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_m3_nine_mul_sq_add_one` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_m3_three_mul_sq_sub` | `[propext, Classical.choice, Quot.sound]` |
| `SuperQuadratic` | `conjecture4_m3_diagonal` | `[propext, Quot.sound]` |

---

## 7. Computational Verification (Python & Google Colab) / 计算验证

- **Local exact witness & schema suite (`pytest -v scripts/verify_witnesses.py`):** **`4 passed in 0.13s`** (484 smoke witnesses + `window_coverage_summary.json` + `colab_superquadratic_recon.json` exact witness checks).
- **Phase 1–2 Deep Colab Sieve (`certificates/colab_deep_verification.json`, 4.16 s):** **27,000,017** $(m, n)$ pairs checked across $m \in [3, 100]$ (up to $n = 2\times 10^6$ for $m \le 15$, $n = 10^6$ for $m \ge 20$), **0 counterexamples** (`Raw0 = 258,854` at $m = 100$ eliminated completely by $r \in [0, 97]$).
- **Phase 1–2 Ordered Coverage (`certificates/window_coverage_summary_colab.json`, 1.63 s):** $N_{\mathrm{tri}}(m) = 2m+1$ for every tested $m \in [3, 50]$.

### Phase 3 Colab Reconnaissance (`certificates/colab_superquadratic_recon.json`, 1.693 s)

Exact 6-permutation criterion check: **`7,140` canonical triples checked, `0` violations.** Multi-layer union fully covered: **`true` for all 17 values of $m \in [4, 120]$.**

| $m$ | $Q_{\mathrm{4perm}}$ | $Q_{\mathrm{6perm}}$ | $Q_{\mathrm{6perm}}/m$ | `gap_bal` | `gap_bal`$/m^2$ | `gap_adv_mod3` | `gap_adv_mod3`$/m^2$ | Union Limit | Full? |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| 4 | 3 | 5 | 1.25 | 31 | 1.94 | 56 | 3.50 | 450 | YES |
| 5 | 7 | 7 | 1.40 | 48 | 1.92 | 145 | 5.80 | 600 | YES |
| 6 | 7 | 7 | 1.17 | 59 | 1.64 | 110 | 3.06 | 750 | YES |
| 7 | 10 | 10 | 1.43 | 89 | 1.82 | 641 | 13.08 | 900 | YES |
| 8 | 10 | 10 | 1.25 | 140 | 2.19 | 524 | 8.19 | 1,050 | YES |
| 10 | 10 | 19 | 1.90 | 217 | 2.17 | 460 | 4.60 | 1,350 | YES |
| 12 | 23 | 28 | 2.33 | 406 | 2.82 | 1,442 | 10.01 | 1,650 | YES |
| 15 | 24 | 28 | 1.87 | 675 | 3.00 | 1,826 | 8.12 | 2,100 | YES |
| 20 | 28 | 28 | 1.40 | 1,546 | 3.87 | 4,533 | 11.33 | 2,850 | YES |
| 25 | 28 | 28 | 1.12 | 2,101 | 3.36 | 6,242 | 9.99 | 3,600 | YES |
| 30 | 46 | 59 | 1.97 | 3,208 | 3.56 | 8,464 | 9.40 | 4,350 | YES |
| 40 | 67 | 88 | 2.20 | 4,579 | 2.86 | 9,838 | 6.15 | 7,800 | YES |
| 50 | 67 | 94 | 1.88 | 8,736 | 3.49 | 8,841 | 3.54 | 12,250 | YES |
| 60 | 94 | 140 | 2.33 | 12,454 | 3.46 | 16,614 | 4.62 | 17,700 | YES |
| 80 | 136 | 193 | 2.41 | 25,083 | 3.92 | 58,413 | 9.13 | 31,600 | YES |
| 100 | 172 | 193 | 1.93 | 37,558 | 3.76 | 69,276 | 6.93 | 49,500 | YES |
| 120 | 172 | 277 | 2.31 | 56,437 | 3.92 | 48,991 | 3.40 | 71,400 | YES |

**Isolated Single-Level Canonical Gap Diagnostics:**
- `m = 4, Q = 33`: canonical reps `[[6,6,3], [7,4,4]]` leave internal gaps inside `[132, 163]` (e.g., `134, 137, 138, 139, 140`), immediately covered by neighboring-$Q$ witnesses `[4,134,3,6,5,1]`, `[4,137,3,7,4,0]`, `[4,138,0,8,3,0]`, `[4,139,0,8,3,1]`, and `[4,140,0,4,7,0]`.
- `m = 6, Q = 8`: unique canonical rep `[[4,2,2]]` misses only `{55, 60}` inside `[51, 64]`, immediately covered by `[6,55,0,2,4,1]` ($Q=7$) and `[6,60,3,4,0,2]` ($Q=9$).

---

## 8. Related Work, Limitations & Open Problems / 相关工作、局限性与未解问题

**English.** Sun (2009) posed the conjectures in OEIS A160324, formalized as open targets in `google-deepmind/formal-conjectures`. Partial prior work includes Yi Yu (Dec 2026, Zenodo `10.5281/zenodo.24803509`, AI-assisted, unformalized) discussing superquadratic bounds $n \le \max\{m(m+1), c\,m^{2+\eta}\}$ and `Ranbaixin/a160324-square-divisors` (`m = 3` non-squarefree `6n+1`). Pushing `conjecture4` uniformly into the superquadratic regime $c\,m^{2+\eta}$ or proving `conjecture2` beyond $\Omega(m^3)$ / all $n$ requires either quantitative multi-level density lemmas or equidistribution of ternary quadratic forms (Duke's theorem, absent from Mathlib4). Future milestones include: (1) upstreaming `GaussEureka.lean` toward the full Legendre three-square theorem in Mathlib4; (2) reserving $k$ polygonal summands in `conjecture2` to reach $O(m^k)$ polynomial regimes; and (3) formalizing the $m = 3$ square-divisor reduction.

**简体中文。** 孙智伟（2009）提出 OEIS A160324 猜想并由 `formal-conjectures` 收录；近期相关工作包括 Yu 的超二次界预印本（AI 辅助、未形式化）及 `Ranbaixin/a160324-square-divisors`（$m=3$ 非无平方因子 $6n+1$）。将 `conjecture4` 推进至超二次区间或证明 `conjecture2` 全部自然数情形仍需多层级密度论证或三元二次型等分布理论（如 Duke 定理）。后续方向包括：将 `GaussEureka.lean` 补全为一般勒让德三平方和定理、在猜想 2 中预留更多多边形数项以推进至更高次多项式区间，以及形式化 $m=3$ 的平方因子约化。

---

## References / 参考文献

1. N. C. Ankeny, *Sums of three squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
2. Z.-W. Sun, *OEIS A160324*, On-Line Encyclopedia of Integer Sequences (2009). <https://oeis.org/A160324>
3. Google DeepMind, *formal-conjectures* (`FormalConjectures/OEIS/160324.lean`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`). <https://github.com/google-deepmind/formal-conjectures>
4. The mathlib Community, *Mathlib4* (`v4.36.0` / `v4.38.0-rc2`). <https://github.com/leanprover-community/mathlib4>
5. Y. Yu, *Preprint on superquadratic bounds for OEIS A160324 Conjecture 4*, Zenodo (Dec 2026). <https://doi.org/10.5281/zenodo.24803509> (AI-assisted, unformalized).
6. `Ranbaixin/a160324-square-divisors`, *Partial results on $m=3$ when $6n+1$ has a non-trivial square divisor*. <https://github.com/Ranbaixin/a160324-square-divisors>
7. J. Yong Kah Fai (`yongkahfai`), *Conjecture-A160324: Lean 4 formalization and Colab verification artifacts* (2026). <https://github.com/yongkahfai/Conjecture-A160324>
