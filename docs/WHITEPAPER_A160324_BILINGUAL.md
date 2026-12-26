# Formalizing the Quadratic Regime of OEIS A160324 Conjectures 4 and 2 in Lean 4 — With a From-Scratch Proof of Gauss's Eureka Theorem

# OEIS A160324 猜想 4 与猜想 2 二次区间的 Lean 4 形式化证明——附高斯尤里卡定理的从零形式化

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Date / 日期：** 2026-12-26  
**Repository / 代码仓库：** <https://github.com/yongkahfai/Conjecture-A160324>  
**Upstream Target / 上游目标：** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`)  
**Languages / 语言：** Academic English + 简体中文（逐节对照）

---

## Abstract / 摘要

**English.** We present a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization establishing the **entire quadratic regime** $0 \le n \le m(m+1)$ for all $m > 2$ of **Zhi-Wei Sun's Conjecture 4 and Conjecture 2** from OEIS A160324, exactly matching the formal statements in `google-deepmind/formal-conjectures`. Because neither Gauss's Eureka theorem nor Legendre's three-square theorem is available in Mathlib4 (`v4.36.0` or `v4.38.0-rc2`), we first formalize **Gauss's Eureka theorem** from scratch in Lean 4 (`proofs/GaussEureka.lean`, 1,006 lines) following Ankeny's (1957) geometry-of-numbers proof. We then combine canonical Eureka triples, permutation and $0 \leftrightarrow 1$ flip window stitching, a uniform polynomial overlap inequality across consecutive triangular levels $Q \to Q+1$, and an explicit base bridge $[0, 3m+3]$ to prove unconditionally that for all $m > 2$ and all $n \le m(m+1)$, both `conjecture4` and `conjecture2` hold (`proofs/OeisA160324_Quadratic.lean`, 637 lines; building on `proofs/OeisA160324_Target1.lean`, 351 lines). All **19 audited theorems** across 1,994 lines of Lean 4 compile cleanly with `-DwarningAsError=true` and depend exclusively on the standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets). We pair the formal proofs with exact arbitrary-precision Python witness verification (`pytest`: 3/3 passed) and high-throughput Google Colab Numba sieves checking **27,000,017** $(m, n)$ pairs across $m \in [3, 100]$ with **zero counterexamples**. Finally, we state explicitly that the unrestricted conjectures ($n > m(m+1)$, including $m = 3$ for large squarefree $6n+1$) remain open problems in mathematics.

**简体中文。** 本文给出 **OEIS A160324** 中孙智伟**猜想 4 与猜想 2**（精确匹配 `google-deepmind/formal-conjectures` 的形式化陈述）在**完整二次区间** $0 \le n \le m(m+1)$（对所有 $m > 2$）上的完整 Lean 4 形式化证明，全程零 `sorry`、零 `native_decide`。由于 Mathlib4（`v4.36.0` 与 `v4.38.0-rc2`）均未收录高斯尤里卡定理（Gauss's Eureka theorem）或勒让德三平方和定理，我们首先依据 Ankeny（1957）的几何数论证明，在 Lean 4 中**从零形式化了高斯尤里卡定理**（`proofs/GaussEureka.lean`，1,006 行）。随后，结合规范化尤里卡三元组、置换与 $0 \leftrightarrow 1$ 翻转的窗口拼接引理、相邻三角数层级 $Q \to Q+1$ 之间的一致多项式重叠不等式以及显式基础区间桥接 $[0, 3m+3]$，我们无条件地证明了对一切 $m > 2$ 和一切 $n \le m(m+1)$，猜想 4 与猜想 2 均成立（`proofs/OeisA160324_Quadratic.lean`，637 行；基于 `proofs/OeisA160324_Target1.lean`，351 行）。全部 3 个 Lean 模块共 1,994 行代码、**19 个审计定理**均在 `-DwarningAsError=true` 下零警告零错误编译通过，且仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`（或其真子集）。同时，我们提供精确任意精度 Python `int` 见证验证（`pytest` 3/3 通过）以及在 Google Colab 上使用 Numba 执行的高吞吐筛法验证：在 $m \in [3, 100]$ 范围内共检验 **27,000,017** 个 $(m, n)$ 组合，**零反例**。最后，我们明确说明无限制猜想（$n > m(m+1)$，包括 $m=3$ 时大无平方因子 $6n+1$ 的情形）仍为数学中的未解问题。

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
- **Conjecture 2 (`OeisA160324.conjecture2`):** For every $m > 2$ and every $n \in \mathbb{N}$, there exist $x : \mathrm{Fin}\,m \to \mathbb{N}$ such that
  $$n = \sum_{i=0}^{m-1} p_{m+i+1}(x_i).$$

Notice that when $m = 3$, the remainder budget is $r \le 0$, so Conjecture 4 reduces directly to representing every $n \in \mathbb{N}$ as a sum of one square, one pentagonal number, and one hexagonal number ($p_4 + p_5 + p_6$).

**简体中文。** 对整数 $k \ge 3$ 与 $x \in \mathbb{N}$，`FormalConjectures/OEIS/160324.lean` 中第 $x$ 个 $k$-边形数（从 0 开始索引）定义为 $p_k(x) = (k-2)\cdot\frac{x(x-1)}{2} + x$。记第 $x$ 个三角数为 $T_x = \mathrm{tri}(x) = x(x-1)/2$，则 $p_k(x) = (k-2)T_x + x$，且 $p_k(0)=0, p_k(1)=1, p_k(2)=k$。孙智伟（2009 年 8 月 21 日，OEIS A160324）提出的两个猜想表述为：

- **猜想 4（`OeisA160324.conjecture4`）：** 对任意 $m > 2$ 与任意 $n \in \mathbb{N}$，存在 $x_1, x_2, x_3, r \in \mathbb{N}$ 且 $r \le m - 3$，使得
  $$n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r.$$
- **猜想 2（`OeisA160324.conjecture2`）：** 对任意 $m > 2$ 与任意 $n \in \mathbb{N}$，存在 $x : \mathrm{Fin}\,m \to \mathbb{N}$，使得
  $$n = \sum_{i=0}^{m-1} p_{m+i+1}(x_i).$$

特别地，当 $m = 3$ 时余数上界为 $r \le 0$，猜想 4 退化为将每个自然数 $n$ 表示为一个正方形数、一个五边形数与一个六边形数之和（$p_4 + p_5 + p_6$）。

### 1.2 Scope & Honesty Declaration / 范围与严谨性声明

> **Scope Boundary / 证明边界声明**
>
> 1. **What IS formally proved (zero `sorry`, zero `native_decide`, standard Lean axioms only):**
>    - **Gauss's Eureka Theorem** (`GaussEureka.gauss_eureka`) and the congruence case $N \equiv 3 \pmod 8$ of Legendre's three-square theorem (`GaussEureka.sum_three_squares_of_mod_eight_eq_three`), proved **from scratch** in Lean 4 (neither theorem exists in Mathlib4 `v4.36.0` or `v4.38.0-rc2`, which only provide `SumTwoSquares.lean` and `SumFourSquares.lean`).
>    - The **complete quadratic regime** $\forall m > 2, \forall n \le m(m+1)$ of both **`OeisA160324.conjecture4`** and **`OeisA160324.conjecture2`**.
> 2. **What is NOT claimed / 尚未解决的部分:**
>    - The unrestricted conjectures ($\forall m > 2, \forall n \in \mathbb{N}$, i.e., $n > m(m+1)$) — including $m = 3$ for large squarefree $6n+1$ — remain **open research problems** in mathematics. Our Lean proofs make no claim beyond $n \le m(m+1)$.

### 1.3 Summary of Main Contributions / 主要贡献概要

1. **Theorem 1 (`GaussEureka.gauss_eureka`):** From-scratch Lean 4 formalization of Gauss's Eureka theorem via Ankeny's (1957) proof using $2\times 2$ unimodular reduction, Minkowski's convex body theorem, PID orthogonal splitting over $\mathbb{Z}$, Dirichlet's theorem on primes in arithmetic progressions, CRT, and Jacobi reciprocity.
2. **Theorem 2 (`OeisA160324.conjecture4_le_two_mul`, `conjecture2At_of_conjecture4At`):** Exact $\mathbb{N}$-decomposition, completing-the-square identities, sharp linear bound $n \le 2m$ (matching the empirical ordered triangular gap $N_{\mathrm{tri}}(m) = 2m+1$), and formal implication `conjecture4 → conjecture2`.
3. **Theorem 3 (`OeisA160324.conjecture4_quadratic`, `conjecture2_quadratic`):** Unconditional formal proof that both Conjecture 4 and Conjecture 2 hold for **all** $m > 2$ and **all** $n \le m(m+1)$, using canonical Eureka triples, window stitching, and a uniform polynomial overlap inequality (`eureka_step_overlap`).
4. **Verification & Benchmarks:** Strict automated verification script (`scripts/verify_lean.ps1`), 19-theorem `#print axioms` audit, exact Python witness verifier (`pytest`: 3/3 passed), and live Google Colab Numba sieves checking **27,000,017** $(m, n)$ pairs across $m \in [3, 100]$ with **0 counterexamples**.

---

## 2. Algebraic Reductions, Window Geometry & Conjecture 2 Corollary / 代数约简、余数窗口几何与猜想 2 推论

**Source module / 对应模块：** `proofs/OeisA160324_Target1.lean` (351 lines)

### 2.1 Exact Polygonal Decomposition & Completing the Square / 精确多边形数分解与配方恒等式

**Theorem 2.1 (`three_polygonal_decomp`).** For all $m \ge 1$ and $x_1, x_2, x_3 \in \mathbb{N}$,
$$p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) = (m - 1)(T_{x_1} + T_{x_2} + T_{x_3}) + (T_{x_2} + 2T_{x_3}) + (x_1 + x_2 + x_3).$$

*English.* This identity is established purely over $\mathbb{N}$ (avoiding subtraction truncation via `m + 1 - 2 = m - 1`, `m + 2 - 2 = (m - 1) + 1`, `m + 3 - 2 = (m - 1) + 2`). It cleanly separates the **level** $Q = T_{x_1} + T_{x_2} + T_{x_3}$ (multiplied by $m-1$) from the **permutation-sensitive shift** $T_{x_2} + 2T_{x_3}$ and the **linear sum** $x_1 + x_2 + x_3$.

*简体中文。* 该恒等式完全在自然数 $\mathbb{N}$ 上建立（避免了自然数减法截断）。它将三项多边形数之和清晰拆分为：主层级项 $(m-1)Q$（其中 $Q = T_{x_1} + T_{x_2} + T_{x_3}$）、对置换敏感的偏移项 $T_{x_2} + 2T_{x_3}$，以及线性项 $x_1 + x_2 + x_3$。

**Theorem 2.2 (`completing_the_square_int`, `weighted_three_squares_int`).** For $k \ge 2$,
$$8(k-2)p_k(x) + (k-4)^2 = \bigl(2(k-2)x - (k-4)\bigr)^2 \quad \text{in }\mathbb{Z}.$$
Setting $a = m-1$, $b = m$, $c = m+1$, and $u_1 = 2ax_1 - (a-2)$, $u_2 = 2bx_2 - (b-2)$, $u_3 = 2cx_3 - (c-2)$, every representation $n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r$ yields the weighted ternary sum-of-squares identity
$$8abc(n-r) + bc(a-2)^2 + ac(b-2)^2 + ab(c-2)^2 = bc\,u_1^2 + ac\,u_2^2 + ab\,u_3^2.$$

### 2.2 Remainder-Window Overlap Lemmas / 余数窗口重叠引理

**English.** Every triple $(x_1, x_2, x_3)$ with base value $s = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3)$ covers the discrete interval $[s, s + m - 3]$ of width $m - 2$ (just one element short of the modulus $m - 1$).

- **Lemma 2.3 (`overlap_covers_interval`):** If $m \ge 3$, $s_1 \le s_2$, and $s_2 - s_1 \le m - 2$, then the union $[s_1, s_1 + m - 3] \cup [s_2, s_2 + m - 3]$ equals the contiguous interval $[s_1, s_2 + m - 3]$.
- **Lemma 2.4 (`overlap_covers_all_residues`):** If $m \ge 3$, $s_1 \le s_2$, and $1 \le s_2 - s_1 \le m - 2$, then the two windows cover every residue class modulo $m - 1$.

**简体中文。** 任意基值为 $s$ 的三元组配合余数 $r \in [0, m-3]$ 覆盖长度为 $m-2$ 的整数窗口 $[s, s+m-3]$（仅比模数 $m-1$ 少 1 个元素）。若两个起点满足 $0 \le s_2 - s_1 \le m-2$，其并集无缝覆盖连续区间 $[s_1, s_2+m-3]$（`overlap_covers_interval`）；若满足 $1 \le s_2 - s_1 \le m-2$，则覆盖模 $m-1$ 的全部剩余类（`overlap_covers_all_residues`）。

### 2.3 Sharp Linear Bound & Conjecture 4 → Conjecture 2 Reduction / 锐利线性界与猜想 4 推猜想 2

- **Theorem 2.5 (`conjecture4_le_two_mul`).** For all $m > 2$ and all $n \le 2m$, `Conjecture4At m n` holds. The proof uses only $\{0, 1\}$-triples (covering $[0, m]$) plus $(2,0,0)$, $(1,2,0)$, and $(2,1,1)$ (covering $[m, 2m]$). Notice that the largest strictly ordered gap $N_{\mathrm{tri}}(m) = 2m+1$ observed across all Colab tests ($m \in [3, 50]$) confirms this bound is **sharp** for ordered triples (`x1 ≥ x2 ≥ x3`).
- **Kernel-Checked Finite Certificates (`conjecture4_m3_le_40`, `conjecture4_m4_le_40`).** Explicit lookup witness tables `witnessM3` and `witnessM4` verified via Lean's kernel `decide` tactic (zero `native_decide`; axioms: `[propext]` only) prove Conjecture 4 for $m \in \{3, 4\}$ and all $n \le 40$.
- **Theorem 2.6 (`conjecture2At_of_conjecture4At`).** For all $m > 2$ and $n \in \mathbb{N}$, `Conjecture4At m n → Conjecture2At m n`. Given $(x_1, x_2, x_3, r)$ with $r \le m-3$, define $x : \mathrm{Fin}\,m \to \mathbb{N}$ by setting $x_0 = x_1, x_1 = x_2, x_2 = x_3$, the next $r$ entries to $1$ (each contributing $p_{m+i+1}(1) = 1$), and the remaining $m - 3 - r$ entries to $0$ (each contributing $0$).

**简体中文。** 定理 `conjecture4_le_two_mul` 无条件证明了对所有 $m > 2, n \le 2m$ 猜想 4 成立；这与 Colab 实验中所有测试 $m \in [3, 50]$ 上有序三元组（$x_1 \ge x_2 \ge x_3$）的首个缺口 $N_{\mathrm{tri}}(m) = 2m+1$ 完全吻合，说明该界对有序情形是锐利的。对于 $m=3, 4$ 且 $n \le 40$，我们用内核 `decide`（零 `native_decide`，仅依赖 `[propext]`）验证了显式见证表。此外，`conjecture2At_of_conjecture4At` 形式化证明了猜想 4 蕴含猜想 2：将余数 $r \le m-3$ 分配到后续 $r$ 个坐标（取值为 $1$），其余 $m-3-r$ 个坐标取 $0$ 即可。

---

## 3. From-Scratch Lean 4 Formalization of Gauss's Eureka Theorem / 高斯尤里卡定理的 Lean 4 从零形式化

**Source module / 对应模块：** `proofs/GaussEureka.lean` (1,006 lines)

**English.** Because Mathlib4 (`v4.36.0` and `v4.38.0-rc2`) includes only `SumTwoSquares.lean` and `SumFourSquares.lean` — lacking both Gauss's Eureka theorem and Legendre's three-square theorem — we formalize **Ankeny's (1957) proof** completely from scratch in five modular stages:

1. **Part 1 — Unimodular Reduction of $2\times 2$ Symmetric Forms (`unimodular_two_exists_orthonormal`):** For any symmetric matrix $B \in M_2(\mathbb{Z})$ with $B_{00}, B_{11} > 0$ and $\det B = 1$, there exists $U \in \mathrm{GL}_2(\mathbb{Z})$ such that $U^\top B U = I_2$. Proved by strong induction on the measure $2(B_{00} + B_{11}) + \mathbf{1}_{B_{00} > B_{11}}$, alternating row/column swaps $S = \begin{pmatrix}0&1\\1&0\end{pmatrix}$ and elementary shears $E = \begin{pmatrix}1&s\\0&1\end{pmatrix}$ with $s = -\operatorname{sgn}(B_{01})$.
2. **Part 2 — Minkowski Convex Body Step (`unimodular_three_exists_unit`):** Given a symmetric $A \in M_3(\mathbb{Z})$ with $\det A = 1$ factored as $A = L^\top L$ for $L \in \mathrm{GL}_3(\mathbb{R})$ with $|\det L| = 1$, consider the lattice $\Lambda = L\mathbb{Z}^3$ and the open Euclidean ball $B(0, r) \subset \mathbb{R}^3$ of radius $r = \sqrt{2}$ (or any $r \in (\sqrt[3]{6/\pi}, \sqrt{2})$). Since $\operatorname{vol}(B(0, r)) = \frac{4}{3}\pi r^3 > 8 = 2^3 \operatorname{covol}(\Lambda)$, Minkowski's theorem (`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`) yields a nonzero integer vector $v \in \mathbb{Z}^3$ with $0 < v^\top A v < 2$, hence $v^\top A v = 1$.
3. **Part 3 — Diagonalization to $I_3$ over $\mathbb{Z}$ (`unimodular_three_represents_sq`):** Extending the unit vector $v_1$ via the orthogonal complement $v_1^\perp = \{w \in \mathbb{Z}^3 : v_1^\top A w = 0\}$ — a free $\mathbb{Z}$-module of rank $2$ since $\mathbb{Z}$ is a PID (`FreeModule.PID`) — yields a unimodular basis change reducing $A$ to $\operatorname{diag}(1, B)$ with $B \in M_2(\mathbb{Z})$ unimodular positive-definite. Applying Part 1 gives $U^\top A U = I_3$, so every value $w^\top A w$ is a sum of three integer squares.
4. **Part 4 — Ankeny's Auxiliary Prime & Gram Matrix (`sum_three_squares_of_mod_eight_eq_three_squarefree`):** For squarefree $m \equiv 3 \pmod 8$, we combine the Chinese Remainder Theorem (`Nat.chineseRemainder`), Dirichlet's theorem on primes in arithmetic progressions (`PrimesInAP`), and Jacobi reciprocity (`JacobiSymbol`) to construct an auxiliary prime $q$ and integers $k, t$ yielding an explicit $3\times 3$ unimodular symmetric positive-definite Gram matrix $A$ with $\det A = 1$ and $A_{00} = m$, together with an explicit real factorization $A = L^\top L$ ($|\det L| = 1$). Applying Part 3 immediately expresses $m$ as a sum of three integer squares.
5. **Part 5 — Square-Factor Descent & Eureka Specialization (`sum_three_squares_of_mod_eight_eq_three`, `gauss_eureka`):** Strong induction divides out any odd prime square factor $p^2 \mid N$ (preserving $N/p^2 \equiv 3 \pmod 8$ since $p^2 \equiv 1 \pmod 8$). Applying this to $N = 8Q + 3$ forces all three squares $u^2, v^2, w^2$ to be odd (modulo 8 analysis), yielding $a = \lfloor u/2\rfloor+1$, $b = \lfloor v/2\rfloor+1$, $c = \lfloor w/2\rfloor+1$ with
   $$Q = \frac{a(a-1)}{2} + \frac{b(b-1)}{2} + \frac{c(c-1)}{2}.$$

**简体中文。** 由于 Mathlib4（`v4.36.0` 与 `v4.38.0-rc2`）仅包含两平方和定理与四平方和定理，不含高斯尤里卡定理和勒让德三平方和定理，我们按 **Ankeny（1957）** 的经典几何数论证明，分五个模块在 `proofs/GaussEureka.lean`（1,006 行）中从零完成了 Lean 4 形式化：

1. **二维幺模二次型约化（`unimodular_two_exists_orthonormal`）：** 对度量 $2(B_{00}+B_{11}) + \mathbf{1}_{B_{00}>B_{11}}$ 作强归纳，交替使用交换矩阵与初等错切矩阵，证明任意正定对称 $\det B = 1$ 的 $2\times 2$ 整矩阵均在 $\mathrm{GL}_2(\mathbb{Z})$ 下合同于 $I_2$。
2. **闵可夫斯基凸体定理步骤（`unimodular_three_exists_unit`）：** 对 $A = L^\top L \in M_3(\mathbb{Z})$（$|\det L| = 1$），取三维欧氏开球 $B(0, r)$ 使体积 $\frac{4}{3}\pi r^3 > 8$ 且 $r^2 \le 2$，应用 Mathlib4 的闵可夫斯基定理得到非零整向量 $v$ 满足 $0 < v^\top A v < 2$，从而 $v^\top A v = 1$。
3. **主理想整环上的正交分裂（`unimodular_three_represents_sq`）：** 利用 $\mathbb{Z}$ 是 PID（`FreeModule.PID`）提取正交补 $v_1^\perp$ 的秩 2 自由基，将 $A$ 约化为 $\operatorname{diag}(1, B)$，再调用第 1 步合同于 $I_3$，从而 $w^\top A w$ 可表为三个整数平方之和。
4. **Ankeny 辅助素数与 Gram 矩阵（`sum_three_squares_of_mod_eight_eq_three_squarefree`）：** 对无平方因子 $m \equiv 3 \pmod 8$，综合中国剩余定理、狄利克雷算术级数素数定理（`PrimesInAP`）与雅可比互反律（`JacobiSymbol`）构造辅助素数 $q$ 以及显式 $3\times 3$ 幺模正定对称矩阵 $A$（满足 $A_{00} = m$ 与 $A = L^\top L$），由第 3 步即得 $m = x^2 + y^2 + z^2$。
5. **平方因子下降与尤里卡定理（`sum_three_squares_of_mod_eight_eq_three`, `gauss_eureka`）：** 强归纳消去奇素数平方因子 $p^2 \mid N$（因 $p^2 \equiv 1 \pmod 8$ 保持同余类）。取 $N = 8Q+3$，模 8 分析强制 $u,v,w$ 全为奇数，令 $a = \lfloor u/2\rfloor+1$ 等即得 $Q = T_a + T_b + T_c$。

---

## 4. Proof of the Complete Quadratic Regime ($n \le m(m+1)$) / 完整二次区间的证明

**Source module / 对应模块：** `proofs/OeisA160324_Quadratic.lean` (637 lines)

### 4.1 Canonical Eureka Triples & Base Bounds / 规范化尤里卡三元组与边界函数

**English.** Since $T_1 = T_0 = 0$, every representation $Q = T_x + T_y + T_z$ can be normalized by replacing any $1$ with $0$ and sorting descending (`gauss_eureka_canonical`), giving a **canonical triple** $(a, b, c)$ satisfying
$$\mathrm{Canonical}(a, b, c) \iff b \le a \;\land\; c \le b \;\land\; a \ne 1 \;\land\; b \ne 1 \;\land\; c \ne 1.$$
Let `zCount a b c` denote the number of zeros in $(a, b, c)$. Across all 6 permutations of $(a, b, c)$ and all independent $0 \leftrightarrow 1$ flips (each adding $+1$ to the linear sum $a+b+c$ while preserving $T_k = 0$), the minimum and maximum base values are:
$$\mathrm{Bmin}_m(a,b,c) = (m-1)Q + (T_b + 2T_c) + (a+b+c),$$
$$\mathrm{Bmax}_m(a,b,c) = (m-1)Q + (T_b + 2T_a) + (a+b+c) + \mathrm{zCount}(a,b,c).$$

**简体中文。** 由于 $T_1 = T_0 = 0$，可将尤里卡三元组中的 $1$ 全部规范化为 $0$ 并降序排列（`gauss_eureka_canonical`），得到规范三元组 $a \ge b \ge c$ 且 $a,b,c \ne 1$。记其中 $0$ 的个数为 $\mathrm{zCount}(a,b,c)$。在所有 6 种置换与独立的 $0 \leftrightarrow 1$ 翻转（保持三角数和不变而线性部分各 $+1$）下，最小与最大基值分别为 $\mathrm{Bmin}_m$ 与 $\mathrm{Bmax}_m$。

### 4.2 Intra-Level Window Stitching / 同层级窗口拼接

**Theorem 4.1 (`canonical_covers_of_spread_le`).** For $m \ge 3$ and any canonical $(a,b,c)$ with spread $T_a - T_c \le m - 2$, the 4-permutation chain $(a,b,c) \to (a,c,b) \to (c,a,b) \to (c,b,a)$ (plus $0 \leftrightarrow 1$ flips on $(c,b,a)$) covers the entire contiguous interval $[\mathrm{Bmin}_m(a,b,c),\, \mathrm{Bmax}_m(a,b,c) + m - 3]$.

**Theorem 4.2 (`canonical_covers_upto_quad`).** For $m \ge 4$, $Q \le m + 1$, and any canonical $(a,b,c)$ summing to $Q$, the interval $[\mathrm{Bmin}_m(a,b,c),\, \min(\mathrm{Bmax}_m(a,b,c) + m - 3,\, m(m+1))]$ is completely covered.

*Proof sketch / 证明概要.* If $T_a - T_c \le m - 2$, Theorem 4.1 applies directly. Otherwise, since $T_a \le Q \le m+1$, the spread satisfies $T_a - T_c \in \{m-1, m, m+1\}$, forcing $c = 0$ and $b \in \{0, 2\}$ (since $b \ge 3 \implies T_b \ge 3 \implies T_a \le m - 2$). Both boundary cases $(a, 0, 0)$ (using 6 permutations/flips covering $0, 1, 2$ offsets) and $(a, 2, 0)$ (using 8 explicit triples from `a, 2, 0` and `0 ↔ 1` flips) are stitched explicitly via `stitch_intervals`.

### 4.3 Inter-Level Polynomial Overlap ($Q \to Q + 1$) / 跨层级多项式重叠不等式

**Theorem 4.3 (`eureka_step_overlap`).** For all $m \ge 3$, all $Q \ge 3$, and **any** canonical triples $(a,b,c)$ summing to $Q$ and $(a',b',c')$ summing to $Q+1$,
$$\mathrm{Bmin}_m(a',b',c') \le \mathrm{Bmax}_m(a,b,c) + (m - 2).$$

*English.* Rearranging the definition of $\mathrm{Bmin}_m$ and $\mathrm{Bmax}_m$ cancels $(m-1)Q$ completely! The overlap holds universally for **all** $m \ge 3$ whenever the $m$-independent combinatorial inequality holds:
$$S' + 2 \le (T_{a'} - T_{c'}) + (T_a - T_c) + S + \mathrm{zCount}(a,b,c),$$
where $S = a+b+c$ and $S' = a'+b'+c'$. Letting $f := (T_a - T_c) + S + \mathrm{zCount}(a,b,c)$, we prove:
- **Small range ($3 \le Q \le 8$):** `small_overlap_all` verifies all tuples over `Fin 5` via Lean's kernel `decide` tactic (zero `native_decide`).
- **Quadratic bounds ($Q \ge 9$):**
  - `f_sq_lower`: $24Q + 9 \le (2f - 3)^2$ (proved in $\mathbb{Z}$ by case analysis on $c = 0, b = 0$).
  - `g_sq_upper`: $(2S' - 3)^2 \le 24(Q+1) + 9$ (Cauchy–Schwarz on $(a', b', c')$).
- **Case A (flat, $a' = c'$):** Then $b' = a'$, $Q + 1 = 3T_{a'}$, $a' \ge 4$. We deduce $a \ge a' + 1$ and $c \le a' - 1$, giving $T_a - T_c \ge 2a' - 1$. Combining with `caseA_S_bound` (showing $S \ge a' + 3$) yields $(T_a - T_c) + S \ge 3a' + 2 = S' + 2$.
- **Case B (non-flat, $c' < a'$):** Then $a' \ge 4$ implies $T_{a'} - T_{c'} \ge 3$, and `caseB_bound` derives $S' \le f$ from $(2S'-5)^2 < 24Q+9 \le (2f-3)^2$, giving $S' + 2 < 3 + f \le (T_{a'}-T_{c'}) + f$.

**简体中文。** 将 $\mathrm{Bmin}_m$ 与 $\mathrm{Bmax}_m$ 相减后，$(m-1)Q$ 项精确抵消，因此跨层级重叠不等式完全归结为与 $m$ 无关的组合不等式 $S'+2 \le (T_{a'}-T_{c'}) + f$（其中 $f = (T_a-T_c)+S+\mathrm{zCount}(a,b,c)$）。对 $3 \le Q \le 8$，由内核 `decide` 在 `Fin 5` 上穷举验证（`small_overlap_all`）；对 $Q \ge 9$，利用二次上下界 `f_sq_lower`（$24Q+9 \le (2f-3)^2$）与 `g_sq_upper`（$(2S'-3)^2 \le 24(Q+1)+9$），分平坦型（$a'=c'$，结合 `caseA_S_bound` 得 $(T_a-T_c)+S \ge 3a'+2 = S'+2$）与非平坦型（$c'<a'$，利用 $T_{a'}-T_{c'} \ge 3$ 与 `caseB_bound` 得 $S' \le f$）两种情形严密闭合。

### 4.4 Base Bridge & Headline Theorems / 基础桥接与主定理

- **Theorem 4.4 (`conjecture4_le_three_mul_add_three`).** For all $m \ge 4$ and $n \le 3m + 3$, `Conjecture4At m n` holds (extending `conjecture4_le_two_mul` across $[2m+1, 3m+3]$ via $(0,1,2)$, $(1,1,2)$, $(2,2,0)$, $(2,2,1)$, $(2,1,2)$, $(3,0,0)$, and $(0,0,3)$).
- **Induction (`covers_upto_Q`):** Starting from the canonical triple $(3,0,0)$ at $Q = 3$ (whose $\mathrm{Bmin}_m(3,0,0) = 3m \le 3m+3$ overlaps Theorem 4.4) and applying Theorems 4.2 and 4.3 inductively via `gauss_eureka_canonical`, every $Q \in [3, m+1]$ extends contiguous coverage from $0$ up to $\min(\mathrm{Bmax}_m(a,b,c) + m - 3,\, m(m+1))$.
- **Theorem 4.5 (`conjecture4_quadratic` & `conjecture2_quadratic`).** For all $m > 2$ and all $n \le m(m+1)$:
  - If $m = 3$, then $m(m+1) = 12 \le 40$, discharged directly by `conjecture4_m3_le_40`.
  - If $m \ge 4$, evaluate `covers_upto_Q` at $Q = m + 1$, where $\mathrm{Bmax}_m(a,b,c) + (m-3) \ge (m-1)(m+1) + (m+1) = m(m+1)$, completing the proof of **`conjecture4_quadratic`**. Applying `conjecture2At_of_conjecture4At` yields **`conjecture2_quadratic`**.

---

## 5. Formal Verification Engineering & `#print axioms` Audit / 形式化验证工程与公理审计

**English.** Verification is fully automated by `scripts/verify_lean.ps1` and `scripts/check_axioms.lean`:
1. **Comment-stripped forbidden-token scan:** A nested-comment Lean lexer strips `--` and `/- ... -/` comments across all three modules and rejects any occurrence of `sorry`, `admit`, `native_decide`, `decide +native`, or `axiom`. Result: **OK — none found.**
2. **Upstream build:** `lake build 'FormalConjectures.OEIS.«160324»'` — **Build completed successfully (18,863 jobs).**
3. **Strict compilation:** All three modules compiled to `.olean` with `-DwarningAsError=true` — **zero errors, zero warnings.**
4. **Axiom audit (`check_axioms.lean`):** Confirms no `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` appears in any of the **19 audited theorems**.

**简体中文。** 验证流水线由 `scripts/verify_lean.ps1` 与 `scripts/check_axioms.lean` 全自动执行，包含：（1）剥离 Lean 嵌套注释后的禁用词扫描（`sorry`、`admit`、`native_decide`、`decide +native`、`axiom`）零命中；（2）上游目标 `FormalConjectures.OEIS.«160324»` 构建成功（18,863 jobs）；（3）三个证明模块均在 `-DwarningAsError=true` 下零警告零错误编译为 `.olean`；（4）全部 **19 个定理**通过 `#print axioms` 审计，仅依赖标准公理。

| Module / 模块 | Theorem / Lemma / 定理名称 | Axioms / 依赖公理 |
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
| `OeisA160324_Quadratic` | **`conjecture4_quadratic`** | `[propext, Classical.choice, Quot.sound]` |
| `OeisA160324_Quadratic` | **`conjecture2_quadratic`** | `[propext, Classical.choice, Quot.sound]` |

---

## 6. Computational Verification (Python & Google Colab) / 计算验证

### 6.1 Exact Local Witness Verification (`pytest`) / 本地精确见证校验

**English.** `scripts/verify_witnesses.py` validates every saved witness using arbitrary-precision Python `int` arithmetic (no floating-point rounding) and checks the JSON schema of window coverage summaries. On `certificates/bounded_witnesses_smoke.json` (484 witnesses), `pytest -v scripts/verify_witnesses.py` reports **`3 passed in 0.12s`**.

**简体中文。** `scripts/verify_witnesses.py` 使用任意精度 Python `int`（零浮点误差）验证所有本地见证文件及覆盖汇总 schema。对 `certificates/bounded_witnesses_smoke.json`（484 组见证）运行 `pytest -v scripts/verify_witnesses.py` 全部通过（**3/3，0.12 秒**）。

### 6.2 Ordered Triangular Coverage Benchmark (`window_coverage_summary_colab.json`) / 有序三角数覆盖基准

Runtime: Google Colab (Python `3.13.18`, Linux x86_64, 2 CPUs, Numba `0.64.0`, PyTorch `2.14.1+cpu`), total elapsed **1.63 s**:

| $m$ | Ordered Gap $N_{\mathrm{tri}}(m)$ | $N_{\mathrm{tri}}(m) / m^2$ | Full Check Limit | Counterexample | Min Ways | `Raw0` ($r=0$ gaps) |
| ---: | ---: | ---: | ---: | :---: | ---: | ---: |
| 3 | **7** ($2m+1$) | 0.7778 | 500,000 | NONE | 1 | 0 |
| 4 | **9** ($2m+1$) | 0.5625 | 500,000 | NONE | 1 | 7 |
| 5 | **11** ($2m+1$) | 0.4400 | 500,000 | NONE | 1 | 18 |
| 6 | **13** ($2m+1$) | 0.3611 | 500,000 | NONE | 1 | 33 |
| 7 | **15** ($2m+1$) | 0.3061 | 500,000 | NONE | 1 | 75 |
| 8 | **17** ($2m+1$) | 0.2656 | 500,000 | NONE | 1 | 119 |
| 10 | **21** ($2m+1$) | 0.2100 | 500,000 | NONE | 1 | 253 |
| 12 | **25** ($2m+1$) | 0.1736 | 1,000,000 | NONE | 1 | 594 |
| 15 | **31** ($2m+1$) | 0.1378 | 1,000,000 | NONE | 1 | 1,049 |
| 20 | **41** ($2m+1$) | 0.1025 | 1,000,000 | NONE | 1 | 2,719 |
| 30 | **61** ($2m+1$) | 0.0678 | 1,000,000 | NONE | 1 | 10,412 |
| 50 | **101** ($2m+1$) | 0.0404 | 1,000,000 | NONE | 1 | 48,065 |

### 6.3 Deep Sieve Verification — 27,000,017 Pairs (`colab_deep_verification.json`) / 深度筛法验证

Total elapsed **4.16 s**; **27,000,017** $(m, n)$ pairs checked; **0 counterexamples**:

| $m$ | Limit $n$ | Counterexample | Min Ways ($n\ge 0$) | Min Ways ($n\ge 100$) | $\arg\min$ ($n\ge 100$) | `Raw0` ($r=0$ gaps) | Time (s) |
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

**Key Empirical Observations / 核心实验发现：**
1. Across every tested $m \in [3, 50]$, strictly ordered triples hit $N_{\mathrm{tri}}(m) = 2m+1$, matching our sharp formal bound `conjecture4_le_two_mul`.
2. In permutation-covering diagnostics ($Q \le 120$), $m=4$ yielded 41 single-triple permutation gaps and 1 union gap ($Q=33$); $m=6$ yielded 4 single-triple gaps and 1 union gap ($Q=8$); $m \in \{5,7,8,10\}$ had 0 union gaps.
3. Even though `Raw0` (values missed when $r = 0$) grows sharply to **258,854** at $m = 100$, the remainder window $r \in [0, m-3]$ eliminates **100%** of those gaps.

---

## 7. Related Work, Limitations & Open Problems / 相关工作、局限性与未解问题

**English.**
- **Upstream formulation:** Sun (2009) posed the conjectures on mixed polygonal representations (OEIS A160324), formalized as open targets in `google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/160324.lean`).
- **Recent partial progress:** Yi Yu (Dec 2026, Zenodo preprint `10.5281/zenodo.24803509`, AI-assisted, unformalized) analyzes a superquadratic bound $n \le \max\{m(m+1), c\,m^{2+\eta}\}$. Separately, the community repository `Ranbaixin/a160324-square-divisors` studies the $m=3$ case when $6n+1$ possesses a non-trivial square divisor.
- **Why the unrestricted conjecture remains open:** Beyond $n = m(m+1)$, the single-level triangular spread $T_a - T_c$ can exceed $m$, so permutations of a single Eureka triple leave gaps wider than the remainder window $r \le m-3$. Meanwhile, the $m=3$ case ($r = 0$) asks for universal representability by the inhomogeneous ternary quadratic form $p_4 + p_5 + p_6$ without congruence obstructions; completing-the-square reduces this to ternary sums of squares with congruence conditions whose large squarefree $6n+1$ regime requires deeper genus-theory / modular-form machinery (e.g., Duke's theorem / equidistribution of integer points on ellipsoids) not yet formalized in Mathlib4.
- **Roadmap for future work:**
  1. Formalize the full Legendre three-square theorem in Mathlib4 (`N ≠ 4^a(8b+7)`) building on `proofs/GaussEureka.lean` and consider upstreaming `gauss_eureka`.
  2. Formalize shifted-window / multi-level density arguments to extend `conjecture4_quadratic` beyond $m(m+1)$ into the superquadratic regime $c\,m^{2+\eta}$.
  3. Investigate formalizing the square-divisor reduction for $m = 3$ in Lean 4 as an intermediate milestone.

**简体中文。**
- **相关背景：** 孙智伟（2009）在 OEIS A160324 中提出上述混合多边形数猜想，并被 `google-deepmind/formal-conjectures` 收录为开放目标。近期预印本 Yi Yu（2026 年 12 月，Zenodo `10.5281/zenodo.24803509`，AI 辅助、尚未形式化）讨论了超二次界 $n \le \max\{m(m+1), c\,m^{2+\eta}\}$；开源项目 `Ranbaixin/a160324-square-divisors` 研究了 $m=3$ 且 $6n+1$ 含非平凡平方因子时的情形。
- **未解原因：** 当 $n > m(m+1)$ 时，单一尤里卡三元组的极差 $T_a - T_c$ 可能超过 $m$，仅靠单层级置换与 $r \le m-3$ 不再保证无缝覆盖。而对于 $m=3$（无余数 $r=0$），问题等价于研究非齐次三元二次型 $p_4 + p_5 + p_6$ 的全域表出性，其中大无平方因子 $6n+1$ 的情形涉及更深层的属理论（genus theory）与模形式/椭球整点等分布理论（如 Duke 定理），目前尚未在 Mathlib4 中形式化。
- **后续路线：** （1）在 `GaussEureka.lean` 基础上补全一般勒让德三平方和定理并评估回馈 Mathlib4；（2）形式化多层级/超二次密度论证以突破 $m(m+1)$；（3）在 Lean 4 中形式化 $m=3$ 的平方因子约化作为阶段性里程碑。

---

## References / 参考文献

1. N. C. Ankeny, *Sums of three squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
2. Z.-W. Sun, *OEIS A160324*, On-Line Encyclopedia of Integer Sequences (2009). <https://oeis.org/A160324>
3. Google DeepMind, *formal-conjectures* (`FormalConjectures/OEIS/160324.lean`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`). <https://github.com/google-deepmind/formal-conjectures>
4. The mathlib Community, *Mathlib4* (`v4.36.0` / `v4.38.0-rc2`). <https://github.com/leanprover-community/mathlib4>
5. Y. Yu, *Preprint on superquadratic bounds for OEIS A160324 Conjecture 4*, Zenodo (Dec 2026). <https://doi.org/10.5281/zenodo.24803509> (AI-assisted, unformalized).
6. `Ranbaixin/a160324-square-divisors`, *Partial results on $m=3$ when $6n+1$ has a non-trivial square divisor*. <https://github.com/Ranbaixin/a160324-square-divisors>
7. `yongkahfai/Conjecture-A160324`, *Lean 4 quadratic-regime formalization and Colab verification artifacts* (2026). <https://github.com/yongkahfai/Conjecture-A160324>
