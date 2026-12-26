# Formalizing OEIS A160324 Conjectures 4 and 2 in Lean 4: From Gauss's Eureka Theorem to Positive-Density Progressions & a Super-Polynomial Degree Tower (`v3.0`)

# OEIS A160324 猜想 4 与猜想 2 的 Lean 4 形式化证明：从高斯尤里卡定理到正密度等差数列与超多项式次数塔（`v3.0`）

**Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`)  
**Date / 日期：** 2026-12-26  
**Version / 版本：** `v3.0` (Phases 1–4 complete)  
**Repository / 代码仓库：** <https://github.com/yongkahfai/Conjecture-A160324>  
**Upstream Target / 上游目标：** `FormalConjectures.OEIS.«160324»` (`google-deepmind/formal-conjectures`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`, Lean `v4.36.0`)  
**Languages / 语言：** Academic English + 简体中文（逐节对照）

---

## Abstract / 摘要

**English.** We present a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization establishing unconditional polynomial, super-polynomial, positive-density, and unbounded results for **Zhi-Wei Sun's Conjecture 4 and Conjecture 2** from OEIS A160324, exactly matching `google-deepmind/formal-conjectures`. Across Phases 1–3 (`proofs/GaussEureka.lean`, 1,006 lines; `proofs/OeisA160324_Target1.lean`, 351 lines; `proofs/OeisA160324_Quadratic.lean`, 637 lines; `proofs/OeisA160324_SuperQuadratic.lean`, 1,111 lines — all kept byte-for-byte untouched in `v3.0`), we formalized **Gauss's Eureka theorem** from scratch via Ankeny (1957), extended **`conjecture4` unconditionally to $n \le m(m+2)$**, reached **`conjecture2` unconditionally in the cubic $\Omega(m^3)$ regime** ($\forall m \ge 12, n \le \lfloor m^3/4\rfloor$), and constructed explicit unbounded ($n\to\infty$) bands and three exact $m=3$ quadratic families. **New in `v3.0` (Phase 4, `proofs/OeisA160324_SquareDivisors.lean`, 1,860 lines)**, we prove: (1) the **exact $m = 3$ orthogonal octant sphere bijection** $s^2+t^2+u^2 = 2(6n+1)$ and a **direct Ankeny even-sphere three-squares theorem** (`sum_three_squares_of_two_mul_odd`); (2) **two unconditional positive-density arithmetic progressions for $m = 3$** via pure kernel `decide` (zero lookup tables): `conjecture4_m3_pos_density_49` ($n = 2401k + 400$, 0-split Weyl cover, 22 matrices, density $1/2401$) and `conjecture4_m3_pos_density_35` ($n = 1225k + 204$, 2-way Weyl split, $19+17$ matrices, density $1/1225$; **combined union density $\approx 0.1216\%$**), plus `Conjecture2At 3` corollaries; (3) the **remainder-window forced square-divisor lemma** `exists_remainder_dvd_sq` for general $m \ge d^2 + 2$; and (4) the **polygonal buffer-squaring engine** for `conjecture2`, establishing **`conjecture2_quintic`** ($\forall m \ge 40, \forall n \le \lfloor m^5/32\rfloor$) and the **super-polynomial degree-doubling tower** **`conjecture2_degree_tower`** ($\forall t, m \ge \max(128, 16(4t+10)^2), \forall n \le 32m\lfloor m/64\rfloor^{2^t} = \Omega(m^{2^t+1})$). All **48 audited theorems** across 5 Lean modules (**4,965 lines**) compile with `-DwarningAsError=true` using standard axioms `[propext, Classical.choice, Quot.sound]` (or strict subsets) only. Live Google Colab runs verify **27,000,017** $(m,n)$ pairs (0 counterexamples), **7,140** Phase 3 6-permutation triples (0 violations), **9,667,737** $m = 3$ sphere bijection checks (0 failures), and **295,059** forced square-divisor triples (0 failures). Unrestricted `conjecture4` ($n > m(m+2)$), unrestricted `conjecture2` (fixed $m$, arbitrarily large $n$), and $m = 3$ for large squarefree $6n+1$ remain open problems in mathematics.

**简体中文。** 本文给出 **OEIS A160324** 中孙智伟**猜想 4 与猜想 2**（精确匹配 `google-deepmind/formal-conjectures`）的完整 Lean 4 形式化证明（`v3.0`），全程零 `sorry`、零 `native_decide`。在保持第一至三阶段全部 4 个模块（`GaussEureka`、`Target1`、`Quadratic`、`SuperQuadratic`，共 3,105 行）**零字节改动**的前提下，**`v3.0` 新增第四阶段（`proofs/OeisA160324_SquareDivisors.lean`，1,860 行）**，无条件证明了：（1）**$m = 3$ 正交八分球面双射** $s^2+t^2+u^2 = 2(6n+1)$ 与**直接 Ankeny 偶球面三平方和定理**（`sum_three_squares_of_two_mul_odd`）；（2）仅用纯内核 `decide`（零查表）证明 **$m = 3$ 的两条无条件正密度等差数列**：`conjecture4_m3_pos_density_49`（$n = 2401k + 400$，零剖分 Weyl 覆盖，22 矩阵，密度 $1/2401$）与 `conjecture4_m3_pos_density_35`（$n = 1225k + 204$，二剖分 Weyl 覆盖，$19+17$ 矩阵，密度 $1/1225$；**合并并集渐近密度约 $0.1216\%$**）及其 `Conjecture2At 3` 推论；（3）一般 $m \ge d^2 + 2$ 上的**余数窗口强迫平方因子引理** `exists_remainder_dvd_sq`；以及（4）面向 `conjecture2` 的**多边形数缓冲平方引擎**：无条件证明**五次突破 `conjecture2_quintic`**（$\forall m \ge 40, \forall n \le \lfloor m^5/32\rfloor$）与**超多项式倍次塔 `conjecture2_degree_tower`**（$\forall t, m \ge \max(128, 16(4t+10)^2), \forall n \le 32m\lfloor m/64\rfloor^{2^t} = \Omega(m^{2^t+1})$）。全部 5 个 Lean 模块（**4,965 行**）、**48 个审计定理**在 `-DwarningAsError=true` 下零警告零错误编译通过，仅依赖标准公理。Google Colab 计算验证累计完成 **27,000,017** 对深度筛法（零反例）、**7,140** 组 6 置换检验（零违例）、**9,667,737** 次 $m=3$ 球面双射检验（零失败）以及 **295,059** 组平方因子检验（零失败）。无限制猜想（`conjecture4` 的 $n > m(m+2)$、`conjecture2` 固定 $m$ 的任意大 $n$，及 $m=3$ 大无平方因子 $6n+1$）仍为数学开放问题。

---

## 1. Introduction & Scope / 引言与证明边界

For $k \ge 3$ and $x \in \mathbb{N}$, `FormalConjectures/OEIS/160324.lean` defines $p_k(x) = (k-2)\cdot\frac{x(x-1)}{2} + x$. Writing $T_x = \mathrm{tri}(x) = x(x-1)/2$:
- **Conjecture 4 (`OeisA160324.conjecture4`):** $\forall m > 2, \forall n \in \mathbb{N}, \exists x_1, x_2, x_3, r \in \mathbb{N},\; r \le m-3 \land n = p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r$.
- **Conjecture 2 (`OeisA160324.conjecture2`):** $\forall m > 2, \forall n \in \mathbb{N}, \exists x : \mathrm{Fin}\,m \to \mathbb{N},\; n = \sum_{i=0}^{m-1} p_{m+i+1}(x_i)$.

> **Scope Boundary / 证明边界声明 (`v3.0`)**
> - **Formally proved (5 modules, 4,965 lines, 48 audited theorems, zero `sorry`, zero `native_decide`):**
>   - **Gauss's Eureka Theorem** from scratch (`GaussEureka.lean`, Ankeny 1957).
>   - **`conjecture4`:** unconditional for $n \le m(m+2)$ (`m > 2`), unbounded bands, and **positive asymptotic density $\approx 0.1216\%$ at $m = 3$** (`2401k+400` and `1225k+204`).
>   - **`conjecture2`:** unconditional **cubic** ($m \ge 12, n \le m^3/4$), **quintic** ($m \ge 40, n \le m^5/32$), and **super-polynomial tower** $\Omega(m^{2^t+1})$ for all $t \in \mathbb{N}$ ($m \ge \max(128, 16(4t+10)^2), n \le 32m\lfloor m/64\rfloor^{2^t}$), plus the same positive-density APs at $m = 3$.
> - **Not claimed / 尚未解决的部分:** Unrestricted `conjecture4` ($n > m(m+2)$), unrestricted `conjecture2` (fixed $m$, arbitrarily large $n$), and $m = 3$ for large squarefree $6n+1$ remain **open research problems**.

---

## 2–5. Summary of Immutable `v2.0` Foundation (Phases 1–3) / `v2.0` 基础回顾（零改动）

All four `v2.0` Lean modules remain byte-for-byte unchanged (`git diff` empty):
- **Phase 1 (`OeisA160324_Target1.lean`, 351 lines):** `three_polygonal_decomp`, `completing_the_square_int`, `weighted_three_squares_int`, `overlap_covers_interval`, `overlap_covers_all_residues`, sharp `conjecture4_le_two_mul`, kernel `decide` certificates for $m \in \{3,4\}, n \le 40$, and `conjecture2At_of_conjecture4At`.
- **Phase 1 (`GaussEureka.lean`, 1,006 lines):** From-scratch Ankeny (1957) proof exporting `unimodular_three_represents_sq`, `sum_three_squares_of_mod_eight_eq_three`, and `gauss_eureka`.
- **Phase 2 (`OeisA160324_Quadratic.lean`, 637 lines):** Canonical Eureka triples, 4-permutation stitching, unbounded `eureka_step_overlap` ($Q \ge 3$), and `conjecture4_quadratic` / `conjecture2_quadratic` ($n \le m(m+1)$).
- **Phase 3 (`OeisA160324_SuperQuadratic.lean`, 1,111 lines):** `canonical_covers_of_six_perm` ($2\min(d_1,d_2) \le m-2 \land |d_1-d_2| \le m-2$), `tri_split_mod3`, `gauss_eureka_nonskew`, `conjecture4_beyond_quadratic` ($n \le m(m+2)$), `eureka_step_overlap_tight`, `conjecture4_tight_interval` ($r \le m-4$), `conjecture2_cubic_exact`, `conjecture2_cubic` ($\forall m \ge 12, n \le \lfloor m^3/4\rfloor$), unbounded bands, and three exact $m=3$ quadratic families (`9k^2+1`, `3k^2-k`, `9T_k+3k`).

---

## 6. Phase 4 Breakthrough: Square-Divisor Rotations & Super-Polynomial Degree Tower / 第四阶段突破

**Source module / 对应模块：** `proofs/OeisA160324_SquareDivisors.lean` (1,860 lines)

### 6.1 `m = 3` Orthogonal Octant Sphere Bijection & Even-Sphere Ankeny Theorem

Define $s = 2x + 3y + 2z - 1$, $t = 2x - 3y + 2z$, $u = 2x - 4z + 1$. Direct polynomial expansion (`m3_orthogonal_sphere_int`) gives
$$s^2 + t^2 + u^2 = 12x^2 + 6(3y^2 - y) + 12(2z^2 - z) + 2 = 2(6n + 1).$$
Its inverse cone normals $(1,-1,0)$, $(1,1,-2)$, $(1,1,1)$ are **mutually orthogonal**, defining an exact orthogonal octant ($1/8$ of $S^2$). `m3_of_orthogonal_cone` proves that any $(s,t,u) \in \mathbb{Z}^3$ on $s^2+t^2+u^2=2(6n+1)$ satisfying $s-t+1 \in 6\mathbb{N}$, $s+t-2u+3 \in 12\mathbb{N}$, and $s+t+u \in 6\mathbb{N}$ yields `Conjecture4At 3 n`.

Because $2M = 2(6k+1)$ is $2$ or $6 \pmod 8$ rather than $3 \pmod 8$, it cannot invoke `sum_three_squares_of_mod_eight_eq_three`. Instead, **`sum_three_squares_of_two_mul_odd`** handles $M = 1$ directly ($2 = 1^2 + 1^2 + 0^2$) and for odd $M \ge 3$ constructs a prime $q > 2M$ via CRT + Dirichlet (`q ≡ -1 mod M`, `q ≡ 1 mod 8` if $M \equiv 1 \pmod 4$ else `3 mod 8`), builds the unimodular Gram matrix $A = \begin{pmatrix} 2M & 0 & 1 \\ 0 & q & b \\ 1 & b & c \end{pmatrix}$ ($\det A = 1$), and invokes `GaussEureka.unimodular_three_represents_sq` directly.

### 6.2 Euler/Hurwitz Rotations & Unconditional Positive-Density Progressions (`m = 3`)

Given any seed $v_0$ with $\|v_0\|^2 = 2(6k+1)$, signed permutation sorting (`weyl_sort`) moves $v_0$ into the $1/48$ fundamental Weyl chamber $s_0 \ge t_0 \ge u_0 \ge 0$. Any integer $3 \times 3$ similarity $R$ satisfying $R^\top R = d^2 I_3$ (`euler_rot_norm_sq`) maps the entire cone into $\{n_1, n_2, n_3 \ge 0\}$ by nonnegativity whenever it does so on the corner rays. Using a pure-`Nat` mod-12 checker verified by kernel `decide` (zero `native_decide`, zero lookup tables):
- **`conjecture4_m3_pos_density_49`:** $\forall k \in \mathbb{N},\; \mathrm{Conjecture4At}\,3\,(2401k + 400)$ (0-split Weyl chamber, 22 explicit matrices, 288/288 mod-12 residues covered, asymptotic density $1/2401 \approx 0.0416\%$).
- **`conjecture4_m3_pos_density_35`:** $\forall k \in \mathbb{N},\; \mathrm{Conjecture4At}\,3\,(1225k + 204)$ (2-way Weyl split along $s_0 - t_0 \ge t_0 - u_0$, $19+17 = 36$ explicit matrices, 288/288 each half, asymptotic density $1/1225 \approx 0.0816\%$).
- Together with their `Conjecture2At 3` corollaries, the union achieves **asymptotic density $1/1225 + 1/2401 - 1/60025 \approx 0.1216\%$**.

### 6.3 Forced Square Divisors (`m ≥ d² + 2`)

**Theorem (`exists_remainder_dvd_sq`).** For every odd $d$ coprime to $(m-1)m(m+1)$ with $m \ge d^2 + 2$ and every $n \in \mathbb{N}$, there exists $r \le m - 3$ such that
$$d^2 \mid 8(m-1)m(m+1)(n - r) + C_m,$$
where $C_m = bc(a-2)^2 + ac(b-2)^2 + ab(c-2)^2$ for $(a,b,c)=(m-1,m,m+1)$.

### 6.4 Polygonal Buffer-Squaring Engine: Quintic & Super-Polynomial Tower (`conjecture2`)

- **Generic Combinator (`conjecture2_buffer_extend`):** If `Conjecture2WindowFree m a b` ($a < b \le m$) covers $[L, U]$ and $(m+a-1)(X-1)+1 \le U-L$, greedy `Nat.findGreatest` sliding of $p_{m+a+1}$ extends `Conjecture2WindowFree m (a+1) b` to $[L, p_{m+a+1}(X) + U]$, squaring the buffer width ($U_{\mathrm{next}} \approx U^2/(2m)$).
- **Quintic Milestone (`conjecture4_slack2_interval`, `conjecture2_quintic`):** For $t = 2$ ($r \le m-5$), overlap holds for **all $Q \ge 3$**, covering $[3m, (m-1)(m-4)]$ for $m \ge 8$. Two buffer-squaring steps ($X_1 = m - 10$, $X_2 = \lfloor(m-20)m/2\rfloor$) coupled with `conjecture2_cubic` prove unconditionally:
  $$\forall m \ge 40,\; \forall n \le \lfloor m^5 / 32 \rfloor,\quad \mathrm{Conjecture2At}\,m\,n.$$
- **Super-Polynomial Tower (`eureka_step_overlap_general`, `conjecture2_degree_tower`):** Using the exact quadratic identity $(3a' - S)(3a' + S - 3) = (a-b)^2 + (b-c)^2 + (a-c)^2 + 6$ in the flat case $a' = c'$, cross-level overlap holds for all $t \in \mathbb{N}$ and all $Q \ge 3T_{4t+9} + 1$. Coupling $[0, L_t]$ to `conjecture2_cubic` eliminates all small-$Q$ bridging, and inducting `conjecture2_buffer_extend` $t$ times with invariant $U_j - L_t \ge 32m\lfloor m/64\rfloor^{2^j}$ proves unconditionally:
  $$\forall t, m, n \in \mathbb{N},\; m \ge \max\!\bigl(128,\, 16(4t+10)^2\bigr) \land n \le 32m\lfloor m/64 \rfloor^{2^t} \implies \mathrm{Conjecture2At}\,m\,n.$$

---

## 7. Complete 48-Theorem `#print axioms` Audit / 48 个定理公理审计

`scripts/verify_lean.ps1` → **`ALL LEAN CHECKS PASSED.`** (5 modules, 4,965 lines, `-DwarningAsError=true`, zero forbidden tokens, zero warnings, `git diff` empty across all 4 `v2.0` modules).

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

---

## 8. Computational Verification (Python & Google Colab) / 计算验证

- **Local `pytest -v scripts/verify_witnesses.py`:** **`5 passed in 0.35s`** (484 witnesses, ordered coverage, Phase 3 recon, Phase 4 rotation orthogonality/ray/mod-12 checks & tower invariants).
- **Phases 1–3 Colab Certificates:** **27,000,017** $(m,n)$ pairs (`0` counterexamples, 4.16 s); `N_tri(m) = 2m+1` for `m ∈ [3,50]` (1.63 s); **7,140** Phase 3 triples (`0` violations, 1.693 s).
- **Phase 4 Colab Reconnaissance (`certificates/colab_phase4_sqdiv_recon.json`, 40.685 s):**
  - **Probe 1 (`m = 3`):** `9,667,737` sphere bijection checks (`0` failures, `0` missing `n ∈ [0, 100,000]`); `d = 49` cover (`22` matrices, `288/288` mod-12, `0` empirical failures on `k ∈ [0, 10,000]`); `d = 35` 2-way split cover (`19 + 17` matrices, `288/288` each, `0` empirical failures on `k ∈ [0, 10,000]`); union density `0.00121616`.
  - **Probe 2 (`m ≥ 4`):** `59` `(m, d)` pairs, `295,059` `(m, d, n)` triples (`0` failures).
  - **Probe 3 (`conjecture2` tower):** `t = 2` fails only `Q ∈ {1, 2}`; `U_2(m) ≥ m^5 / 32` for all `m ≥ 30` (at `m = 40`, $U_2 = 4,287,255 \ge 3,200,000$; at `m = 200`, $U_2 \approx 0.1024\,m^5$); general tower invariants `t ∈ [1..4]` (degrees `3, 5, 9, 17`) all `true`.

| $m$ | $L = 3m$ | $U_0$ | $U_1$ | $U_2$ | $m^5 / 32$ | $U_2 / m^5$ | $U_3$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 30 | 90 | 754 | 7,495 | 788,262 | 759,375 | 0.0324 | $8.62 \times 10^9$ |
| 40 | 120 | 1,404 | 19,704 | 4,287,255 | 3,200,000 | 0.0419 | $2.00 \times 10^{11}$ |
| 50 | 150 | 2,254 | 42,854 | 16,603,230 | 9,765,625 | 0.0531 | $2.46 \times 10^{12}$ |
| 100 | 300 | 9,504 | 418,104 | 831,647,881 | 312,500,000 | 0.0832 | $3.26 \times 10^{15}$ |
| 200 | 600 | 39,004 | 3,666,104 | 32,774,683,761 | 10,000,000,000 | 0.1024 | $2.61 \times 10^{18}$ |

---

## References / 参考文献

1. N. C. Ankeny, *Sums of three squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
2. Z.-W. Sun, *OEIS A160324*, On-Line Encyclopedia of Integer Sequences (2009). <https://oeis.org/A160324>
3. Google DeepMind, *formal-conjectures* (`FormalConjectures/OEIS/160324.lean`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`). <https://github.com/google-deepmind/formal-conjectures>
4. The mathlib Community, *Mathlib4* (`v4.36.0` / `v4.38.0-rc2`). <https://github.com/leanprover-community/mathlib4>
5. Y. Yu, *Preprint on superquadratic bounds for OEIS A160324 Conjecture 4*, Zenodo (Dec 2026). <https://doi.org/10.5281/zenodo.24803509> (AI-assisted, unformalized).
6. `Ranbaixin/a160324-square-divisors`, *Partial results on $m=3$ when $6n+1$ has a non-trivial square divisor*. <https://github.com/Ranbaixin/a160324-square-divisors>
7. J. Yong Kah Fai (`yongkahfai`), *Conjecture-A160324: Lean 4 formalization and Colab verification artifacts* (2026). <https://github.com/yongkahfai/Conjecture-A160324>
