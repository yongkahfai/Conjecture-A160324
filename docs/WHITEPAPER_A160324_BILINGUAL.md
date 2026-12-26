# Formalizing OEIS A160324 Conjectures 1, 2, and 4 in Lean 4: From Gauss's Eureka Theorem to Positive-Density Progressions and a Super-Polynomial Degree Tower (`v3.1`)

# OEIS A160324 猜想 1、2 与 4 的 Lean 4 形式化证明：从高斯尤里卡定理到正密度等差数列与超多项式次数塔（`v3.1`）

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Date / 日期：** 2026-12-26  
**Version / 版本：** `v3.1` (Self-Contained Archival Monograph, Phases 1–4 complete)  
**Repository / 代码仓库：** <https://github.com/yongkahfai/Conjecture-A160324>  
**Upstream Target / 上游目标：** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`)  
**Languages / 语言：** Academic English + 简体中文（逐节对照）

---

## Abstract / 摘要

**English.** We present a self-contained, zero-`sorry`, zero-`native_decide` Lean 4 formalization establishing unconditional polynomial, super-polynomial, positive-density, and unbounded results for **Zhi-Wei Sun's Conjectures 4, 2, and 1** from OEIS A160324 [2], matching `google-deepmind/formal-conjectures` [3] verbatim. Because neither Gauss's Eureka theorem nor Legendre's three-square theorem exists in Mathlib4 [4] (`v4.36.0` or `v4.38.0-rc2`), we formalize from scratch both **Gauss's Eureka theorem** (`proofs/GaussEureka.lean`, 1,006 lines, Ankeny 1957 [1]) and the **even-sphere three-squares theorem** $2M = s^2 + t^2 + u^2$ for all odd $M$ (`sum_three_squares_of_two_mul_odd`), covering two of the three congruence classes of Legendre's three-square theorem. Across Phases 1–3 (all four `v2.0` modules kept byte-for-byte untouched: `Target1`, 351 lines; `GaussEureka`, 1,006 lines; `Quadratic`, 637 lines; `SuperQuadratic`, 1,111 lines), we prove the complete quadratic regime $n \le m(m+1)$, the exact 6-permutation covering criterion, the mod-3 triangular splitting identity (`tri_split_mod3`), **`conjecture4` unconditionally for $n \le m(m+2)$**, the cubic regime **`conjecture2_cubic`** ($\forall m \ge 12,\; n \le \lfloor m^3/4 \rfloor$), unbounded ($n\to\infty$) bands, and three exact $m=3$ quadratic families. In Phase 4 (`proofs/OeisA160324_SquareDivisors.lean`, **1,955 lines**, exact `wc -l`, `v3.1`), we prove: (1) the **exact $m = 3$ orthogonal octant sphere bijection** $s^2+t^2+u^2 = 2(6n+1)$ and even-sphere Ankeny theorem; (2) **two unconditional positive-density arithmetic progressions at $m = 3$** via pure kernel `decide` (zero lookup tables): $n = 2401k + 400$ (22 matrices, 0-split Weyl cover, density $1/2401$) and $n = 1225k + 204$ ($19+17$ matrices, 2-way Weyl split, density $1/1225$; **combined union density $\approx 0.1216\%$**), bridged directly to **Sun's `conjecture1`** ($0 < a(n)$) via `conjecture1_pos_density_49` and `conjecture1_pos_density_35`; (3) **`exists_remainder_dvd_sq`** forcing $d^2 \mid 8(m-1)m(m+1)(n-r)+C_m$ via $r \le m-3$ whenever $m \ge d^2+2$; and (4) the **polygonal buffer-squaring engine** for `conjecture2`, yielding **`conjecture2_quintic`** ($\forall m \ge 40,\; n \le \lfloor m^5/32 \rfloor$) and the **super-polynomial degree-doubling tower** **`conjecture2_degree_tower`** ($\forall t, m \ge \max(128,16(4t+10)^2),\; n \le 32m\lfloor m/64 \rfloor^{2^t} = \Omega(m^{2^t+1})$, attaining quasi-exponential height $\exp(\Omega(\sqrt{m}\log m))$ when $t \asymp \sqrt{m}/16$). All **52 audited theorems** across 5 Lean modules (**5,060 lines**, exact `wc -l`) compile with `-DwarningAsError=true` using standard axioms only. Live Google Colab runs confirm **27,000,017** $(m,n)$ pairs (0 counterexamples), **7,140** Phase 3 triples (0 violations), **9,667,737** $m = 3$ sphere bijection checks (0 failures), and **295,059** forced square-divisor triples (0 failures).

**简体中文。** 本文为 **OEIS A160324** 猜想 4、猜想 2 与猜想 1 的自包含归档版 Lean 4 形式化专著（`v3.1`），精确匹配 `google-deepmind/formal-conjectures` [3]，全程零 `sorry`、零 `native_decide`。由于 Mathlib4 [4]（`v4.36.0` 与 `v4.38.0-rc2`）均未收录高斯尤里卡定理或勒让德三平方和定理，我们依据 Ankeny（1957）[1] 从零形式化了**高斯尤里卡定理**（`GaussEureka.lean`，1,006 行）与**偶球面三平方和定理**（`sum_three_squares_of_two_mul_odd`：$2M = s^2+t^2+u^2$，覆盖一切奇数 $M$），已证明勒让德三平方和定理三大同余类中的两类。在保持全部四个 `v2.0` 模块零字节改动（`Target1` 351 行、`GaussEureka` 1,006 行、`Quadratic` 637 行、`SuperQuadratic` 1,111 行）的基础上，我们完整呈现第一至三阶段与第四阶段（`OeisA160324_SquareDivisors.lean`，**1,955 行**，精确 `wc -l`）：（1）$m=3$ 正交八分球面双射 $s^2+t^2+u^2=2(6n+1)$ 与偶球面 Ankeny 定理；（2）纯内核 `decide` 验证的两条 $m=3$ 无条件正密度等差数列：$n=2401k+400$（22 矩阵，密度 $1/2401$）与 $n=1225k+204$（$19+17$ 矩阵，密度 $1/1225$；**合并并集密度约 $0.1216\%$**），并新增直接桥接至**孙智伟猜想 1**（$0 < a(n)$）的定理 `conjecture1_pos_density_49` 与 `conjecture1_pos_density_35`；（3）$m\ge d^2+2$ 的强迫平方因子引理 `exists_remainder_dvd_sq`；以及（4）多边形数缓冲平方引擎，证毕**五次界 `conjecture2_quintic`**（$\forall m\ge 40, n\le \lfloor m^5/32\rfloor$）与**超多项式倍次塔 `conjecture2_degree_tower`**（$\Omega(m^{2^t+1})$，取 $t\asymp \sqrt{m}/16$ 时达准指数高度 $\exp(\Omega(\sqrt{m}\log m))$）。全部 5 个模块（精确 `wc -l` 共 **5,060 行**）、**52 个审计定理**在 `-DwarningAsError=true` 下仅依赖标准公理通过；Google Colab 计算验证全部零失败。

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

**简体中文。** `FormalConjectures/OEIS/160324.lean` [3] 定义了 0 起始的 $k$ 边形数 $p_k(x)=(k-2)T_x+x$ 与表示数序列 $a(n)$。注意到当 $m=3$ 时 $r\le 0$，因此 `Conjecture4At 3 n` 与孙智伟猜想 1 完全等价。

> **Scope Boundary / 证明边界声明 (`v3.1`)**
> - **Formally proved (5 modules, 5,060 lines exact `wc -l`, 52 audited theorems, zero `sorry`, zero `native_decide`):**
>   - **Three-Squares Infrastructure (2 of 3 Legendre classes):** Gauss's Eureka theorem ($N \equiv 3 \pmod 8$, `GaussEureka.lean`, 1,006 lines) and even-sphere representation ($N = 2M \equiv 2,6 \pmod 8$, `OeisA160324_SquareDivisors.lean`), both from scratch via Ankeny (1957) [1].
>   - **`conjecture4`:** unconditional for $n \le m(m+2)$ (`m > 2`), unbounded bands, and positive asymptotic density $\approx 0.1216\%$ at $m = 3$.
>   - **`conjecture1` ($m=3$, `0 < a n`):** direct formal bridge yielding unconditional positive asymptotic density $\approx 0.1216\%$ on `2401k+400` and `1225k+204` (zero lookup tables).
>   - **`conjecture2`:** unconditional **cubic** ($m \ge 12, n \le \lfloor m^3/4\rfloor$), **quintic** ($m \ge 40, n \le \lfloor m^5/32\rfloor$), and **super-polynomial tower** $\Omega(m^{2^t+1})$ ($m \ge \max(128, 16(4t+10)^2), n \le 32m\lfloor m/64\rfloor^{2^t}$), attaining quasi-exponential height $\exp(\Omega(\sqrt{m}\log m))$ when $t \asymp \sqrt{m}/16$.
> - **Not claimed / 尚未解决的部分:** Unrestricted `conjecture4` ($n > m(m+2)$), unrestricted `conjecture2` (fixed $m$, arbitrarily large $n$), and unrestricted `conjecture1` ($m = 3$ for large squarefree $6n+1$) remain **open research problems**.

---

## 2. Algebraic Reductions, Base Cases & `conjecture2` Reduction / 代数约简与基础情形

**Source:** `proofs/OeisA160324_Target1.lean` (351 lines, byte-identical since `v1.0`)

- **`three_polygonal_decomp`:** $p_{m+1}(x_1)+p_{m+2}(x_2)+p_{m+3}(x_3) = (m-1)(T_{x_1}+T_{x_2}+T_{x_3}) + (T_{x_2}+2T_{x_3}) + (x_1+x_2+x_3)$ in $\mathbb{N}$.
- **`completing_the_square_int` & `weighted_three_squares_int`:** $8(k-2)p_k(x)+(k-4)^2 = (2(k-2)x-(k-4))^2$, giving $8abc(n-r)+C_m = bc\,u_1^2 + ac\,u_2^2 + ab\,u_3^2$ for $(a,b,c)=(m-1,m,m+1)$.
- **`overlap_covers_interval`, `overlap_covers_all_residues`, `conjecture4_le_two_mul`:** sharp bound $n \le 2m$ for ordered triples, plus pure kernel `decide` lookup tables `conjecture4_m3_le_40` and `conjecture4_m4_le_40` (`[propext]`).
- **`conjecture2At_of_conjecture4At`:** places $r$ trailing `1`s and $m-3-r$ trailing `0`s among $p_{m+4},\dots,p_{2m}$.

**简体中文。** `Target1`（351 行，自 `v1.0` 零改动）建立三项多边形数和的精确自然数分解、整数配方与三元加权平方和恒等式（含常数项 $C_m$）、余数窗口覆盖引理、锐利线性界 $n\le 2m$、仅依赖 `[propext]` 的 $m\in\{3,4\}, n\le 40$ 内核 `decide` 证书及 `conjecture4` → `conjecture2` 推论。

---

## 3. From-Scratch Proof of Gauss's Eureka Theorem / 高斯尤里卡定理从零形式化

**Source:** `proofs/GaussEureka.lean` (1,006 lines, byte-identical since `v1.0`)

Following Ankeny (1957) [1], five stages establish `gauss_eureka` (absent from Mathlib4 [4]):
1. **`unimodular_two_exists_orthonormal`:** strong induction reduces positive-definite symmetric $B \in M_2(\mathbb{Z}), \det B = 1$ to $I_2$.
2. **`unimodular_three_exists_unit`:** Minkowski's convex body theorem on $B(0,r) \subset \mathbb{R}^3$ ($\frac{4}{3}\pi r^3 > 8$) yields a norm-1 vector.
3. **`unimodular_three_represents_sq`:** PID orthogonal complement splitting over $\mathbb{Z}$ reduces $A$ to $I_3$.
4. **`sum_three_squares_of_mod_eight_eq_three_squarefree`:** CRT + Dirichlet's primes in AP + Jacobi reciprocity construct a unimodular Gram matrix $A \in M_3(\mathbb{Z})$ with $A_{00}=m$.
5. **`sum_three_squares_of_mod_eight_eq_three` & `gauss_eureka`:** odd prime square-factor descent and specialization $N = 8Q + 3$.

**简体中文。** `GaussEureka.lean`（1,006 行，自 `v1.0` 零改动）按 Ankeny（1957）[1] 分五步从零完成形式化：二维幺模二次型约化、三维欧氏球闵可夫斯基凸体定理、主理想整环正交分裂、CRT+狄利克雷素数定理+雅可比互反律构造 Gram 矩阵，以及奇素数平方因子下降至 $N=8Q+3$。

---

## 4. Complete Quadratic Regime ($n \le m(m+1)$) / 完整二次区间的证明

**Source:** `proofs/OeisA160324_Quadratic.lean` (637 lines, byte-identical since `v1.0`)

Canonical Eureka triples (`gauss_eureka_canonical`: $a \ge b \ge c$, $a,b,c \ne 1$) with $z := \mathrm{zCount}(a,b,c)$ define $\mathrm{Bmin}_m(a,b,c) = (m-1)Q + (T_b+2T_c) + S$ and $\mathrm{Bmax}_m(a,b,c) = (m-1)Q + (T_b+2T_a) + S + z$. Phase 2 proves 4-permutation stitching (`canonical_covers_of_spread_le`, $T_a-T_c \le m-2$), the unbounded cross-level overlap theorem (`eureka_step_overlap`, all $Q \ge 3$), and the base bridge $[0, 3m+3]$, yielding `conjecture4_quadratic` and `conjecture2_quadratic` for all $m > 2, n \le m(m+1)$.

**简体中文。** 结合规范尤里卡三元组、4 置换拼接、对一切 $Q\ge 3$ 成立的跨层级重叠不等式 `eureka_step_overlap` 与 $[0,3m+3]$ 桥接引理，闭合了全部 $m>2, n\le m(m+1)$ 的二次区间证明。

---

## 5. Phase 3: 6-Perm Covering, Beyond-Quadratic `conjecture4`, & Cubic `conjecture2` / 第三阶段突破

**Source:** `proofs/OeisA160324_SuperQuadratic.lean` (1,111 lines, byte-identical since `v2.0`)

### 5.1 Exact 6-Permutation Adjacent-Spread Covering / 精确 6 置换相邻极差覆盖定理

For $m \ge 3$, $\mathrm{Canonical}(a,b,c)$, $d_1 = T_a - T_b$, $d_2 = T_b - T_c$, `canonical_covers_of_six_perm` shows that if $2\min(d_1,d_2) \le m-2$ and $|d_1-d_2| \le m-2$, all 6 permutations with $\mathrm{zCount}$ zero-flips cover $[\mathrm{Bmin}_m, \mathrm{Bmax}_m + (m-3)]$, doubling the allowable total spread to $2(m-2)$.

**简体中文。** 将 6 个置换偏移量平移 $T_b+2T_c$ 后，相邻间隙最大值为 $\max(2\min(d_1,d_2), |d_1-d_2|) \le m-2$，从而将可允许总极差 $T_a-T_c$ 翻倍至 $2(m-2)$。

### 5.2 Mod-3 Triangular Splitting & `conjecture4_beyond_quadratic` / 模 3 分裂与突破二次界

`tri_split_mod3` decomposes every $T_a$ ($a \ge 4$) into three strictly smaller triangular numbers ($T_{3k}=2T_{2k}+T_{k+1}$, $T_{3k+1}=2T_{2k+1}+T_k$, $T_{3k+2}=T_{2k+2}+T_{2k+1}+T_{k+1}$), giving `gauss_eureka_nonskew` for all $Q \ge 4$. Combined with 6-permutation covering, **`conjecture4_beyond_quadratic`** proves `Conjecture4At m n` for all $m > 2, n \le m(m+2)$.

**简体中文。** `tri_split_mod3` 消除偏斜单三角数见证，配合 6 置换覆盖与少数边界情形显式处理，无条件将 `conjecture4` 推进至 $n \le m(m+2)$。

### 5.3 Tightened Overlap & Cubic $\Omega(m^3)$ Regime for `conjecture2` / 收紧重叠与三次区间突破

`eureka_step_overlap_tight` tightens the overlap gap by $1$ ($m \ge 4, Q \ge 3$), giving `conjecture4_tight_interval` ($r \le m-4$ on $[2m+3, m(m-1)]$, $m \ge 5$). Greedy `Nat.findGreatest` sliding of $p_{m+4}$ yields **`conjecture2_cubic_exact`** and **`conjecture2_cubic`** ($\forall m \ge 12, \forall n \le \lfloor m^3/4\rfloor$).

**简体中文。** 将跨层级重叠间隙收紧 $1$（$r\le m-4$）并释放 $p_{m+4}(x_3)$ 在 $[2m+3,m(m-1)]$ 上贪心滑移，无条件证明猜想 2 对一切 $m\ge 12$ 覆盖至三次界 $\lfloor m^3/4\rfloor$。

### 5.4 Explicit Unbounded ($n \to \infty$) Families / 显式无界无穷族

Diagonal witnesses $(k,k,k)$ cover $[3mT_k+3k, 3mT_k+3k+(m-3)]$ for all $m>2, k\in\mathbb{N}$ (`conjecture4_infinite_bands`, `conjecture2_infinite_bands`, `conjecture4_unbounded`, `conjecture2_unbounded`). For $m=3$ ($r=0$), three exact quadratic families hold: $9k^2+1$, $3k^2-k$, and $9T_k+3k$ (while $3k^2$ admits no linear witness family since $2b+4f-1=0$ has no integer solution).

**简体中文。** 对角见证 $(k,k,k)$ 覆盖无界区间族；零余数 $m=3$ 上证明了 $9k^2+1$、$3k^2-k$ 与 $9T_k+3k$ 三个精确二次无穷族。

---

## 6. Phase 4: Square-Divisor Rotations, `conjecture1` Positive Density, & Degree Tower / 第四阶段突破

**Source:** `proofs/OeisA160324_SquareDivisors.lean` (1,955 lines exact `wc -l`, `v3.1`)

### 6.1 `m = 3` Orthogonal Octant Sphere Bijection & Even-Sphere Ankeny Theorem / 正交球面双射与偶球面定理

Define $s = 2x + 3y + 2z - 1$, $t = 2x - 3y + 2z$, $u = 2x - 4z + 1$. `m3_orthogonal_sphere_int` proves
$$s^2 + t^2 + u^2 = 12x^2 + 6(3y^2 - y) + 12(2z^2 - z) + 2 = 2(6n + 1).$$
Its inverse cone normals $(1,-1,0)$, $(1,1,-2)$, $(1,1,1)$ are mutually orthogonal (`m3_of_orthogonal_cone`). **`sum_three_squares_of_two_mul_odd`** proves every $2M$ ($M$ odd) is a sum of three squares ($M = 1$ directly; odd $M \ge 3$ via CRT + Dirichlet + unimodular Gram matrix $A = \bigl(\begin{smallmatrix}2M&0&1\\0&q&b\\1&b&c\end{smallmatrix}\bigr)$ + `GaussEureka.unimodular_three_represents_sq`).

**简体中文。** 正交变换将 $m=3, r=0$ 精确双射为标准球面 $s^2+t^2+u^2=2(6n+1)$ 的八分锥；`sum_three_squares_of_two_mul_odd` 直接构造三阶幺模 Gram 矩阵并复用 `unimodular_three_represents_sq`，从而在 Lean 4 中完成勒让德三平方和定理三大同余类中的两类（仅余 $N\equiv 1,5\pmod 8$）。

### 6.2 Positive-Density Progressions for `conjecture4`, `conjecture2`, & Sun's `conjecture1` / 正密度等差数列与猜想 1 桥接

Sorting $v_0$ into the $1/48$ Weyl chamber $s_0 \ge t_0 \ge u_0 \ge 0$ and applying integer similarities $R^\top R = d^2 I_3$ (`euler_rot_norm_sq`) verified by pure kernel `decide` on all 288 mod-12 residues yields:
- **`conjecture4_m3_pos_density_49`:** $\forall k \in \mathbb{N},\; \mathrm{Conjecture4At}\,3\,(2401k + 400)$ (22 matrices, 0-split Weyl cover, density $1/2401$).
- **`conjecture4_m3_pos_density_35`:** $\forall k \in \mathbb{N},\; \mathrm{Conjecture4At}\,3\,(1225k + 204)$ ($19+17$ matrices, 2-way Weyl split, density $1/1225$).
- **`conjecture1_exists_of_conjecture4At_three`, `conjecture1_of_conjecture4At_three`, `conjecture1_pos_density_49`, `conjecture1_pos_density_35` (new in `v3.1`):** direct formal bridge to upstream `0 < OeisA160324.a n`, establishing **unconditional positive asymptotic density $\approx 0.1216\%$ for Sun's Conjecture 1** ($1/1225 + 1/2401 - 1/60025$), alongside `Conjecture2At 3` corollaries.

**简体中文。** 经 Weyl 锥排序与纯内核 `decide` 验证（288/288 模 12 残类，零查表），无条件证毕 $2401k+400$ 与 $1225k+204$ 两条等差数列；`v3.1` 新增 `conjecture1_pos_density_49` 与 `conjecture1_pos_density_35` 直接桥接至上游孙智伟猜想 1 的 `0 < a n`（合并并集密度约 $0.1216\%$）。

### 6.3 Forced Square Divisors (`m ≥ d² + 2`) / 强迫平方因子引理

**`exists_remainder_dvd_sq`** proves that for every odd $d$ coprime to $(m-1)m(m+1)$ with $m \ge d^2+2$ and every $n\in\mathbb{N}$, there exists $r\le m-3$ with $d^2 \mid 8(m-1)m(m+1)(n-r)+C_m$. Note that unlike $m=3$ (standard sphere), general $m\ge 4$ yields an anisotropic diagonal ellipsoid $D_m = \mathrm{diag}(m(m+1),(m-1)(m+1),(m-1)m)$, so lifting to $n\to\infty$ for fixed $m\ge 4$ requires integer automorphs $R^\top D_m R = d^2 D_m$ and an ellipsoid seed.

**简体中文。** `exists_remainder_dvd_sq` 在 $m\ge d^2+2$ 时强制 $d^2$ 整除 $8(m-1)m(m+1)(n-r)+C_m$。一般 $m\ge 4$ 对应各向异性对角椭球 $D_m$，将其提升至 $n\to\infty$ 仍需整数自同构 $R^\top D_m R = d^2 D_m$ 与初始种子。

### 6.4 Polygonal Buffer-Squaring Engine: Quintic, Tower & Quasi-Exponential Height / 多边形数缓冲平方引擎

- **`conjecture2_buffer_extend`:** generic `Nat.findGreatest` buffer-squaring combinator.
- **`conjecture4_slack2_interval` & `conjecture2_quintic`:** $\forall m \ge 40,\; \forall n \le \lfloor m^5/32 \rfloor,\; \mathrm{Conjecture2At}\,m\,n$.
- **`eureka_step_overlap_general` & `conjecture2_degree_tower`:** using $(3a'-S)(3a'+S-3)=(a-b)^2+(b-c)^2+(a-c)^2+6$ and stitching $[0,L_t]$ onto `conjecture2_cubic`, we prove $\forall t, m, n \in \mathbb{N},\; m \ge \max(128, 16(4t+10)^2) \land n \le 32m\lfloor m/64 \rfloor^{2^t} \implies \mathrm{Conjecture2At}\,m\,n$.
- **Quasi-exponential height remark:** optimizing $t := \lfloor(\sqrt{m}/4 - 10)/4\rfloor \asymp \sqrt{m}/16$ yields uniform coverage up to $\exp(\Omega(\sqrt{m}\log m))$ in $m$ (while fixed-$m$, $n\to\infty$ remains open because $t \le m-3$).

**简体中文。** 缓冲平方引擎每激活一个闲置项即将区间宽度近似平方，导出五次界 `conjecture2_quintic`（$\forall m\ge 40, n\le \lfloor m^5/32\rfloor$）与超多项式倍次塔 `conjecture2_degree_tower`（$\Omega(m^{2^t+1})$）；取 $t\asymp \sqrt{m}/16$ 时达准指数高度 $\exp(\Omega(\sqrt{m}\log m))$（固定 $m$ 的 $n\to\infty$ 仍开放）。

---

## 7. Verification Engineering & Complete 52-Theorem `#print axioms` Audit / 形式化验证与 52 个定理公理审计

`scripts/verify_lean.ps1` → **`ALL LEAN CHECKS PASSED.`** (5 modules, **5,060 lines exact `wc -l`**, `-DwarningAsError=true`, zero forbidden tokens, zero warnings, `git diff` empty across all 4 `v2.0` modules).

**简体中文。** `scripts/verify_lean.ps1` 在全部 5 个模块（精确 `wc -l` 共 **5,060 行**）上输出 `ALL LEAN CHECKS PASSED.`，全部 **52 个审计定理**仅依赖标准公理。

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
| `SquareDivisors` | **`conjecture4_m3_pos_density_49`** | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | **`conjecture4_m3_pos_density_35`** | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_m3_pos_density_49` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_m3_pos_density_35` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `exists_remainder_dvd_sq` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture2_buffer_extend` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture4_slack2_interval` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | **`conjecture2_quintic`** | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `eureka_step_overlap_general` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | **`conjecture2_degree_tower`** | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_exists_of_conjecture4At_three` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | `conjecture1_of_conjecture4At_three` | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | **`conjecture1_pos_density_49`** | `[propext, Classical.choice, Quot.sound]` |
| `SquareDivisors` | **`conjecture1_pos_density_35`** | `[propext, Classical.choice, Quot.sound]` |

---

## 8. Computational Verification (Python & Google Colab) / 计算验证

- **Local `pytest -v scripts/verify_witnesses.py`:** **`5 passed in 0.19s`** (includes timing sanity assertion after fixing `t0`/`t_start` shadowing in `colab_jobs/sieve_phase4_sqdiv.py`).
- **Phases 1–2 Colab runs:** **27,000,017** $(m,n)$ pairs (`0` counterexamples, `4.16 s`); `N_tri(m) = 2m+1` for `m ∈ [3,50]` (`1.63 s`).

**简体中文。** 本地精确大整数 Python 套件通过（`5 passed / 0.19s`），并新增修复计时变量遮蔽后的回归校验；下表分别列出第三阶段与第四阶段 Google Colab 完整验证结果。

### Phase 3 Colab Reconnaissance (`certificates/colab_superquadratic_recon.json`, `1.693 s`, `7,140` triples / `0` violations)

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

**Isolated Gap Diagnostics:** `m = 4, Q = 33` (`[[6,6,3],[7,4,4]]`) leaves internal gaps absorbed by neighboring-$Q$ witnesses `[4,134,3,6,5,1]` and `[4,138,0,8,3,0]`; `m = 6, Q = 8` (`[[4,2,2]]`) misses only `{55, 60}`, absorbed by `[6,55,0,2,4,1]` ($Q=7$) and `[6,60,3,4,0,2]` ($Q=9$).

### Refreshed Phase 4 Colab Reconnaissance (`certificates/colab_phase4_sqdiv_recon.json`, total `41.198 s`)

- **Probe 1 (`m = 3`, `40.856 s`):** `9,667,737` sphere bijection checks (`0` failures, `0` missing `n ∈ [0, 100,000]`); `d = 49` cover (`22` matrices, `288/288` mod-12, `0` fails on `k ≤ 10,000`); `d = 35` 2-way split (`19 + 17` matrices, `288/288` each, `0` fails on `k ≤ 10,000`); union density `0.00121616`.
- **Probe 2 (`m ≥ 4`, `0.18 s`):** `59` `(m, d)` pairs, `295,059` `(m, d, n)` triples (`0` failures).
- **Probe 3 (`conjecture2` tower, `0.162 s`):** `t = 2` fails only `Q ∈ {1, 2}`; `U_2(m) ≥ m^5 / 32` for all `m ≥ 30`; tower invariants `t ∈ [1..4]` (degrees `3, 5, 9, 17`) all `true`.

| $m$ | $L = 3m$ | $U_0$ | $U_1$ | $U_2$ | $m^5 / 32$ | $U_2 / m^5$ | $U_3$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 30 | 90 | 754 | 7,495 | 788,262 | 759,375 | 0.0324 | $8.62 \times 10^9$ |
| 40 | 120 | 1,404 | 19,704 | 4,287,255 | 3,200,000 | 0.0419 | $2.00 \times 10^{11}$ |
| 50 | 150 | 2,254 | 42,854 | 16,603,230 | 9,765,625 | 0.0531 | $2.46 \times 10^{12}$ |
| 100 | 300 | 9,504 | 418,104 | 831,647,881 | 312,500,000 | 0.0832 | $3.26 \times 10^{15}$ |
| 200 | 600 | 39,004 | 3,666,104 | 32,774,683,761 | 10,000,000,000 | 0.1024 | $2.61 \times 10^{18}$ |

---

## 9. Related Work, Limitations & Open Problems / 相关工作、局限性与未解问题

**English.** Zhi-Wei Sun [2] posed Conjectures 1, 2, and 4 in OEIS A160324, tracked as open Lean 4 problems in `google-deepmind/formal-conjectures` [3]. Related partial work includes Yu's AI-assisted, unformalized preprint on superquadratic bounds [5] and `Ranbaixin/a160324-square-divisors` [6]. All theorems in our repository [7] are fully kernel-checked in Lean 4 atop Mathlib4 [4] and Ankeny's lattice method [1]. Phase 5 directions: (1) adding $N \equiv 1,5 \pmod 8$ to complete Legendre's three-square theorem for Mathlib4 [4] upstreaming; (2) extending the $m = 3$ kernel-`decide` rotation covers to larger odd moduli ($d \in \{55,65,77,91,\dots\}$) to raise Sun's `conjecture1` positive density; and (3) closing the three-summand barrier for `conjecture4` past $m(m+2)$ and constructing automorphs of $D_m$ for $m \ge 4$.

**简体中文。** 孙智伟 [2] 在 OEIS A160324 中提出猜想 1、2、4，由 `formal-conjectures` [3] 收录；相关工作包括 Yu 的超二次界预印本（AI 辅助、未形式化）[5] 与 `Ranbaixin/a160324-square-divisors` [6]。本仓库 [7] 全部定理均在 Mathlib4 [4] 与 Ankeny 格方法 [1] 之上通过 Lean 4 内核检验。第五阶段方向：（1）补全 $N\equiv 1,5\pmod 8$ 以完成勒让德三平方和定理并回馈 Mathlib4；（2）扩展 $m=3$ 旋转覆盖以提升猜想 1 正密度；（3）突破猜想 4 的 $m(m+2)$ 界并构造 $m\ge 4$ 对角椭球 $D_m$ 的自同构。

---

## References / 参考文献

1. N. C. Ankeny, *Sums of three squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
2. Z.-W. Sun, *OEIS A160324*, On-Line Encyclopedia of Integer Sequences (2009). <https://oeis.org/A160324>
3. Google DeepMind, *formal-conjectures* (`FormalConjectures/OEIS/160324.lean`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`). <https://github.com/google-deepmind/formal-conjectures>
4. The mathlib Community, *Mathlib4* (`v4.36.0` / `v4.38.0-rc2`). <https://github.com/leanprover-community/mathlib4>
5. Y. Yu, *Preprint on superquadratic bounds for OEIS A160324 Conjecture 4*, Zenodo (Dec 2026). <https://doi.org/10.5281/zenodo.24803509> (AI-assisted, unformalized).
6. `Ranbaixin/a160324-square-divisors`, *Partial results on $m=3$ when $6n+1$ has a non-trivial square divisor*. <https://github.com/Ranbaixin/a160324-square-divisors>
7. J. Yong Kah Fai (`yongkahfai`), *Conjecture-A160324: Lean 4 formalization and Colab verification artifacts* (2026). <https://github.com/yongkahfai/Conjecture-A160324>
