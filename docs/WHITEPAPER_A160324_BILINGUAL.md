# Sun's Conjectures on Sums of Polygonal Numbers in Lean 4: OEIS A160324 and its classical foundations

# 孙智伟多边形数和猜想的 Lean 4 形式化：OEIS A160324 及其经典基础

- **Author / 作者：** Jeff Yong Kah Fai (杨家辉) (`yongkahfai`, ORCID: [`0009-0004-6461-3938`](https://orcid.org/0009-0004-6461-3938))
- **Date / 日期：** 2026-12-31 (text revised 2027-01-01)
- **Version / 版本：** `v10.1`
- **Repository / 代码仓库：** <https://github.com/yongkahfai/Conjecture-A160324>
- **Zenodo Concept DOI:** <https://doi.org/10.5281/zenodo.25709353>
- **Lean / Mathlib:** `v4.36.0`

---

## Abstract / 摘要

**English.** Write $p_k(x)$ for the $x$-th $k$-gonal number. In 2009 Zhi-Wei Sun made five conjectures about sums of polygonal numbers of different orders (OEIS A160324). The first says that every natural number is the sum of a square, a pentagonal number, and a hexagonal number. We describe a Lean 4 formalization of results on all five. The main result is a complete proof of Conjecture 2 for every $m \ge 4$: each natural number is a sum $p_{m+1}(x_1) + p_{m+2}(x_2) + \dots + p_{2m}(x_m)$. Hence the full Conjecture 2 is equivalent to Conjecture 1, which is its case $m = 3$. Others had already formalized this theorem by December 10, 2026. Ours is an independent proof, built on one method that turns a statement about all natural numbers into finite checks by the Lean kernel. We also prove Conjecture 4 for all $n \le m(m+3)$, Conjecture 3 for $k \le 100$, and Conjecture 5 on one arithmetic progression for each of $m = 4$ and $m = 5$. Our results on Conjecture 1 cover 17.03% of the natural numbers, but earlier formal proofs already contain them and reach 371 of 455 residue classes (81.5%). The development also proves the three-square theorem and Cauchy's polygonal number theorem, starting from the theorems of Dirichlet and Minkowski in Mathlib. It uses only the three standard axioms and contains no `sorry` and no `native_decide`. Conjectures 1, 3, and 4 and the case $m = 3$ of Conjecture 2 remain open. Conjecture 5 is false at $m = 33$.

**简体中文。** 记 $p_k(x)$ 为第 $x$ 个 $k$ 边形数。2009 年，孙智伟就不同阶多边形数之和提出五个猜想（OEIS A160324），其中第一个断言：每个自然数都是一个平方数、一个五边形数与一个六边形数之和。本文介绍关于这五个猜想的 Lean 4 形式化结果。主要结果是对一切 $m \ge 4$ 完整证明猜想 2：每个自然数都可写成 $p_{m+1}(x_1) + p_{m+2}(x_2) + \dots + p_{2m}(x_m)$。因此完整的猜想 2 等价于猜想 1，即其 $m = 3$ 的情形。他人已于 2026 年 12 月 10 日前完成该定理的形式化；本文给出独立证明，其核心是一种统一方法，把关于全体自然数的命题化为 Lean 内核可检验的有限计算。我们还证明：猜想 4 对一切 $n \le m(m+3)$ 成立；猜想 3 对 $k \le 100$ 成立；猜想 5 在 $m = 4$ 与 $m = 5$ 时各在一个等差数列上成立。关于猜想 1，我们的结果覆盖 17.03% 的自然数，但已包含于更早的形式化结果，后者覆盖 455 个剩余类中的 371 个（81.5%）。本项目还从 Mathlib 中的 Dirichlet 定理与 Minkowski 定理出发，证明了三平方和定理与柯西多边形数定理。全部证明只用三条标准公理，不含 `sorry` 与 `native_decide`。猜想 1、3、4 以及猜想 2 的 $m = 3$ 情形仍未解决；猜想 5 在 $m = 33$ 时不成立。
---

## 1. Introduction / 引言

### 1.1 The conjectures / 五个猜想

For $k \ge 3$ and $x \in \mathbb{N}$, the $x$-th $k$-gonal number is

```math
p_k(x) = (k-2)\,\frac{x(x-1)}{2} + x .
```

Thus $p_3$ gives the triangular numbers, $p_4(x) = x^2$ the squares, $p_5$ the pentagonal numbers, and $p_6$ the hexagonal numbers. Let $a(n)$ be the number of triples $(x,y,z)$ of natural numbers with $n = x^2 + p_5(y) + p_6(z)$. Sun's conjectures [1, 2] are stated in Lean in the `formal-conjectures` repository [3], and we use those definitions unchanged.

**Table 1.** The five conjectures and their status. / 五个猜想及其现状

| Conjecture | Statement | Status |
| :--- | :--- | :--- |
| 1 | $a(n) > 0$ for every $n$ | Open |
| 2 | For every $m > 2$, every $n$ is a sum $p_{m+1}(x_1) + \dots + p_{2m}(x_m)$ | Proved for $m \ge 4$; open for $m = 3$ |
| 3 | Every $k \ge 1$ occurs as a value $a(n)$ | Open |
| 4 | For every $m > 2$, every $n$ is $p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) + r$ with $0 \le r \le m-3$ | Open |
| 5 | For every $m > 2$, every large $n$ is $p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3)$ | False at $m = 33$ [4] |

Three links between them matter below. For $m = 3$, Conjectures 1, 2, and 4 are the same statement. Conjecture 4 at $(m,n)$ implies Conjecture 2 at $(m,n)$: since $p_k(0) = 0$ and $p_k(1) = 1$, the remainder $r \le m-3$ can be written as $r$ ones among the other $m-3$ summands. And Conjecture 5 asks for the remainder $r = 0$.

**简体中文。** 对 $k \ge 3$ 与自然数 $x$，第 $x$ 个 $k$ 边形数为 $p_k(x) = (k-2)x(x-1)/2 + x$。记 $a(n)$ 为满足 $n = x^2 + p_5(y) + p_6(z)$ 的自然数三元组个数。五个猜想及其现状见表 1；Lean 定义逐字采用 `formal-conjectures` 仓库 [3]。三点联系需要注意： $m = 3$ 时猜想 1、2、4 是同一命题；由 $p_k(0) = 0$、 $p_k(1) = 1$，猜想 4 在 $(m,n)$ 处成立即推出猜想 2 在 $(m,n)$ 处成立；猜想 5 要求余项 $r = 0$。

### 1.2 Main results / 主要结果

Each theorem below is proved in Lean. The name of its formal statement is given in brackets.

> **Theorem A** (`conjecture2_all_m_ge_4`). For every $m \ge 4$ and every $n \in \mathbb{N}$ there are $x_1, \dots, x_m \in \mathbb{N}$ with $n = p_{m+1}(x_1) + p_{m+2}(x_2) + \dots + p_{2m}(x_m)$.

> **Theorem B** (`conjecture2_iff_conjecture1`). Conjecture 2 holds for all $m > 2$ if and only if $a(n) > 0$ for all $n$.

> **Theorem C** (`conjecture4_beyond_quadratic_v4`). Conjecture 4 holds for all $m > 2$ and all $n \le m(m+3)$.

> **Theorem D** (`conjecture5_m4_pos_density_1309`, `conjecture5_m5_pos_density_299`). For every $k \in \mathbb{N}$, the number $1309^2 k + 671113$ is a sum $p_5(x) + p_6(y) + p_7(z)$, and the number $299^2 k + 61090$ is a sum $p_6(x) + p_7(y) + p_8(z)$.

> **Theorem E** (`conjecture3_le_100`, `conjecture3_a_unbounded`). Every $k$ with $1 \le k \le 100$ is a value of $a$, and $a$ is unbounded.

> **Theorem F** (`conjecture1_split_5_13_killers_7_29_37_41`, `conjecture1_of_dvd_union_one_percent`). We have $a(n) > 0$ in each of these cases: (i) $-2(6n+1)$ is a nonzero square modulo 5, modulo 13, and modulo at least one of 7, 29, 37, 41; (ii) $d^2$ divides $6n+1$ for some $d$ in $\lbrace 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59\rbrace$.

Case (i) of Theorem F describes $37452/219965 \approx 17.03$% of all $n$. The classical theorems on which these results rest are listed in Section 3.

**简体中文。** 定理 A：对一切 $m \ge 4$ 与一切 $n$，猜想 2 成立。定理 B：完整的猜想 2 等价于猜想 1。定理 C：对一切 $m > 2$ 与 $n \le m(m+3)$，猜想 4 成立。定理 D： $1309^2 k + 671113$ 均可写成 $p_5 + p_6 + p_7$， $299^2 k + 61090$ 均可写成 $p_6 + p_7 + p_8$。定理 E： $1 \le k \le 100$ 均为 $a$ 的取值，且 $a$ 无界。定理 F：在以下两种情形下 $a(n) > 0$：（一） $-2(6n+1)$ 模 5、模 13 以及模 7、29、37、41 中至少一个为非零平方剩余；（二） $6n+1$ 被所列 13 个 $d$ 之一的平方整除。情形（一）约占全体自然数的 17.03%。

### 1.3 What was known before / 与先行工作的比较

Much of this ground had been covered by others before our version 10.1 of December 31, 2026. Table 2 states how each result compares. The descriptions of other work come from its published statements; we did not rebuild those proofs.

**Table 2.** Our results and earlier work. / 本文结果与先行工作

| Our result | Earlier work | Comparison |
| :--- | :--- | :--- |
| Theorems A and B | `open-math-agents`, several pull requests completed by Dec 10, 2026 [4]. Yu: written proof for $m \ge 22$, Dec 3, 2026, not formalized [5] | Same theorem. Ours is an independent proof |
| Theorem C | Yu: written proof for $n \le \max(m(m+1), c m^{2+\eta})$ with unspecified constants $c, \eta > 0$ [6]. PR `#292832`, merged Dec 31, 2026: $2n + 6 \le 3m^2 + 2m$ when $n \ge 30000(m-1)$ [4] | Overlaps. Ours holds for every $m > 2$ with an explicit bound. For large $m$ the other two reach further |
| Theorem D | None in the works cited here | We have not searched exhaustively |
| Theorem E | None in the works cited here | We have not searched exhaustively |
| Theorem F (i) | PR `#288559`, Dec 15, 2026: all $n$ with $6n+1$ a nonsquare modulo 35. PR `#409735`, Dec 30, 2026: also modulo 13, in total 371 of 455 classes [4] | **Contained in the earlier results** |
| Theorem F (ii) | `a160324-square-divisors`: every $d > 1$ [7] | **Contained in the earlier result** |
| Classical theorems | Several formalizations in Isabelle/HOL and Lean 4 (Section 11) | Known theorems, proved again here |

The containment in Theorem F (i) is easy to see. Modulo 5, the condition says that $6n+1$ is congruent to 2 or 3, so $6n+1$ is a nonsquare modulo 5 and therefore modulo 35. Theorem F is thus of interest for its method (Section 7.2), not for its range.

**简体中文。** 在本项目 v10.1（2026 年 12 月 31 日）之前，他人已完成其中相当一部分工作，比较见表 2。定理 A 与 B 此前已由 `open-math-agents` 形式化，本文给出独立证明。定理 C 与已有结果有重叠：本文的界对一切 $m > 2$ 成立且完全显式，但当 $m$ 很大时，另外两项工作的范围更大。定理 F 的两种情形均已包含于更早的结果：情形（一）中 $6n+1$ 模 5 余 2 或 3，故为模 5 非平方剩余，从而也是模 35 非平方剩余。因此定理 F 的意义在于方法，而不在于范围。对他人工作的描述依据其公开说明，我们没有重新编译其证明。

### 1.4 How to read this paper / 阅读指引

Section 4 explains the one method behind most of the results and works through an example that can be checked by hand. Section 5 applies it to prove Theorem A, which is the best place to start after that. Sections 6 to 8 treat the other conjectures. Section 9 describes how large computations were made small enough for the kernel, and Section 10 says what has and has not been verified. Module sizes, certificate data, and the full list of audited theorems are in the appendices.

**简体中文。** 第 4 节说明贯穿全文的方法，并给出可手工核对的例子；第 5 节用它证明定理 A；第 6 至 8 节讨论其余猜想；第 9 节说明如何使大规模计算适合内核检验；第 10 节说明哪些内容已验证、哪些没有。模块规模、证书数据与全部受审计定理见附录。

## 2. Notation and terms / 记号与术语

We write $T_x = x(x-1)/2$, so that $p_k(x) = (k-2)T_x + x$. An integer quadratic form $q$ **represents** $M$ if $q(v) = M$ for some integer vector $v$. The names in the Lean files use some project vocabulary, explained in Table 3.

**Table 3.** Terms used in the Lean files. / Lean 文件中的术语

| Term | Meaning |
| :--- | :--- |
| positive-density progression (`pos_density`) | A theorem about all numbers $D^2 k + c$ with $k \in \mathbb{N}$. Its density is $1/D^2$. 正密度等差数列 |
| similarity of ratio $D$ | An integer matrix $R$ with $q(Rv) = D^2 q(v)$ for all $v$. 相似比为 $D$ 的整数相似变换 |
| cone | The set of vectors with nonnegative coordinates along three given edges. 由三条棱生成的锥 |
| rotation cover | A finite list of similarities such that every starting vector is sent by one of them to a vector with the right signs and residues. 旋转覆盖 |
| `2split`, `4tri`, `8tri`, `16tri` | The cone of starting vectors is cut into 2, 4, 8, or 16 smaller cones, each with its own list. 起始锥的细分方式 |
| split-prime walk | A sequence of rotations with denominators $p$ that stays on one sphere (Section 7.2). 分裂素数游走 |
| killer prime | An auxiliary prime used to settle the last few cases of a walk. 消除素数 |
| Farkas certificate | Nonnegative integer weights showing that a system of linear inequalities has no solution. Farkas 证书 |
| `_S1`, `_S2`, ... | Parts of one large check, placed in separate modules. 同一计算的分片模块 |

**简体中文。** 记 $T_x = x(x-1)/2$，于是 $p_k(x) = (k-2)T_x + x$。若整数向量 $v$ 满足 $q(v) = M$，则称二次型 $q$ 表示 $M$。表 3 解释 Lean 文件中的项目术语。

## 3. Classical input / 经典定理

The method needs to know which numbers certain ternary quadratic forms represent. We prove the following in Lean. Mathlib [8] supplies Dirichlet's theorem on primes in arithmetic progressions and Minkowski's convex body theorem; the rest is part of this project.

**Table 4.** Classical theorems proved in this project. / 本项目证明的经典定理

| Lean name | Statement |
| :--- | :--- |
| `gauss_eureka` | Every natural number is a sum of three triangular numbers (Gauss) |
| `legendre_sum_three_squares_iff` | $N$ is a sum of three squares if and only if $N \ne 4^a(8b+7)$ for all $a, b$ (Legendre) |
| `cauchy_polygonal_number_theorem` | For $k \ge 3$, every natural number is a sum of $k$ $k$-gonal numbers (Fermat, Cauchy) |
| `dickson_2_5_10_of_mod_40` | $2X^2 + 5Y^2 + 10Z^2$ represents every $M$ with $M \equiv 7 \pmod 8$ and $M \equiv 2 \pmod 5$ |
| `regular_1_2_3_of_mod_24` | $X^2 + 2Y^2 + 3Z^2$ represents every $M \equiv 11 \pmod{24}$ |
| `regular_1_2_3_of_three_mul_odd` | $X^2 + 2Y^2 + 3Z^2$ represents $3m_0$ for every odd $m_0$, with $X$ and $Y$ not both divisible by 3 |

### 3.1 Ankeny's construction / Ankeny 构造

All the representation theorems follow a plan due to Ankeny [9]. To show that a form $q$ of determinant $\delta$ represents $M$, one builds a positive definite integer symmetric matrix $A$ of determinant $\delta$ with $M$ in its top left corner. The form with matrix $A$ represents $M$ at $(1,0,0)$. If $A$ is equivalent to the matrix of $q$, then $q$ represents $M$ too. For $N \equiv 1$ or $5 \pmod 8$ and $\delta = 1$, for example, one takes

```math
A = \begin{pmatrix} N & 0 & 1 \\ 0 & 2s & b \\ 1 & b & c \end{pmatrix}, \qquad c = \frac{Nb^2 + 2s + 1}{2sN}, \qquad \det A = 1 .
```

Here $s$ is a prime chosen by Dirichlet's theorem so that $c$ is an integer, which quadratic reciprocity allows. A positive definite integer matrix of determinant 1 in dimension 3 is equivalent to the identity. We prove this with Minkowski's theorem, which gives a vector of length 1. This yields sums of three squares. Similar matrices treat $N \equiv 3 \pmod 8$ and $N$ twice an odd number. Removing factors of 4 then completes Legendre's theorem. Gauss's theorem is the case $N = 8Q + 3$.

**简体中文。** 各表示定理均沿用 Ankeny 的思路 [9]：为证明行列式为 $\delta$ 的型 $q$ 表示 $M$，构造行列式同为 $\delta$、左上角元素为 $M$ 的正定整数对称矩阵 $A$；若 $A$ 与 $q$ 的矩阵等价，则 $q$ 表示 $M$。构造所需的素数由 Dirichlet 定理给出，整除条件由二次互反律保证。 $\delta = 1$ 时用 Minkowski 定理证明 $A$ 等价于单位矩阵，由此得到三平方和定理；取 $N = 8Q + 3$ 即得高斯定理。

### 3.2 Telling two forms apart / 区分两个型

For determinants larger than 1, several forms share the same determinant, and one must show that $A$ is equivalent to the right one. Take $X^2 + 2Y^2 + 3Z^2$, of determinant 6. An elementary bound of Hermite gives a nonzero vector on which the form takes a value $m_1$ with $27 m_1^3 \le 64 \cdot 6$, so $m_1 \le 2$. If $m_1 = 2$, the form takes only even values, which is impossible because $M$ is odd. That leaves two candidates, $\mathrm{diag}(1,2,3)$ and $\mathrm{diag}(1,1,6)$.

The natural idea is to separate them modulo 8, but this fails: $11 = 2^2 + 1^2 + 6 \cdot 1^2$, so the wrong form represents numbers in the same class as $M$. What works is a property modulo 3. Say that a symmetric matrix $G$ has property $P$ if there is a vector $v$ with

```math
v^{\mathsf T} G v \equiv 0 \pmod 3 \qquad \text{and} \qquad Gv \not\equiv 0 \pmod 3 .
```

This does not change when $G$ is replaced by an equivalent matrix. The matrix $\mathrm{diag}(1,1,6)$ does not have property $P$: if $3$ divides $x^2 + y^2 + 6z^2$, then $3$ divides both $x$ and $y$, and hence every coordinate of $Gv = (x, y, 6z)$. But the matrix built by Ankeny's construction has it. Its corner entries are $M \equiv 2 \pmod 3$ and a prime $s \equiv 1 \pmod{24}$, and $v = (1,1,0)$ gives $v^{\mathsf T} A v = M + s \equiv 0 \pmod 3$ while the first coordinate of $Av$ is $M \not\equiv 0$. So $A$ must be equivalent to $\mathrm{diag}(1,2,3)$.

The form $2X^2 + 5Y^2 + 10Z^2$, of determinant 100, is handled in the same way. The bound is $27 m_1^3 \le 6400$, so $m_1 \le 6$, and conditions modulo 5 and 8 leave only $\mathrm{diag}(2,5,10)$. These two proofs do not use Minkowski's theorem.

**简体中文。** 行列式大于 1 时，同一行列式可对应多个型。以行列式为 6 的 $X^2 + 2Y^2 + 3Z^2$ 为例：Hermite 界给出 $27 m_1^3 \le 384$，故 $m_1 \le 2$；由奇偶性排除 $m_1 = 2$ 后，只剩 $\mathrm{diag}(1,2,3)$ 与 $\mathrm{diag}(1,1,6)$。模 8 无法区分二者，因为 $11 = 2^2 + 1^2 + 6 \cdot 1^2$。我们改用模 3 性质 $P$：存在 $v$ 使 $v^{\mathsf T} G v \equiv 0$ 而 $Gv \not\equiv 0 \pmod 3$。该性质在等价变换下不变； $\mathrm{diag}(1,1,6)$ 不具有它，而 Ankeny 矩阵取 $v = (1,1,0)$ 即具有它，故后者必等价于 $\mathrm{diag}(1,2,3)$。行列式为 100 的 $2X^2 + 5Y^2 + 10Z^2$ 可类似处理。这两个证明不使用 Minkowski 定理。

### 3.3 Cauchy's theorem / 柯西定理

Following Nathanson [10], let $b$ be odd with $b^2 < 8a + 4b$ and $6a < b^2 - b + 4$. Then there are natural numbers $x_1, \dots, x_4$ with

```math
T_{x_1} + T_{x_2} + T_{x_3} + T_{x_4} = a, \qquad x_1 + x_2 + x_3 + x_4 = b .
```

This is `nathanson_cauchy_lemma`; it rests on the three-square theorem. Since $p_k(x) = (k-2)T_x + x$, the sum of four $k$-gonal numbers is then $(k-2)a + b$. The other $k - 4$ summands take the values 0 and 1, and a suitable choice of $a$ and $b$ settles all $n \ge 141(k-2)$. The range $n \le 145(k-2)$ is covered by a chain of 291 explicit steps that the kernel checks.

**简体中文。** 依 Nathanson 的方法 [10]，当奇数 $b$ 满足 $b^2 < 8a + 4b$ 与 $6a < b^2 - b + 4$ 时，存在四个自然数，其 $T_{x_i}$ 之和为 $a$、自身之和为 $b$。由 $p_k(x) = (k-2)T_x + x$，四个 $k$ 边形数之和为 $(k-2)a + b$，适当选取 $a$、 $b$ 即可处理 $n \ge 141(k-2)$； $n \le 145(k-2)$ 的部分由内核检验的 291 步显式链覆盖。

## 4. The method / 方法

### 4.1 From polygonal numbers to quadratic forms / 从多边形数到二次型

Completing the square gives

```math
8(k-2)\,p_k(x) + (k-4)^2 = \bigl(2(k-2)x - (k-4)\bigr)^2 .
```

So a sum of three polygonal numbers becomes a sum of three squares with weights. Conversely, a representation by the quadratic form gives back natural numbers $x_i$ provided that the coordinates satisfy certain congruences and are not negative. For example, put

```math
U + 3V = 6x - 1, \qquad \pm(U - V) = 4y - 1, \qquad W = 3w - 1 .
```

Then

```math
U^2 + 2W^2 + 3V^2 = 6\bigl(p_5(x) + p_6(y) + p_8(w)\bigr) + 3 .
```

To write $N$ as $p_5(x) + p_6(y) + p_8(w)$, we therefore need a representation of $6N + 3$ by $U^2 + 2W^2 + 3V^2$ whose coordinates satisfy three congruences and three inequalities.

### 4.2 Scaling by a similarity / 相似变换

A representation theorem gives some vector, but not one with the right signs and residues. The remedy is to have many vectors to choose from. Suppose $6N + 3 = D^2 M$, and let $v_0$ be any representation of $M$. If $R$ is an integer matrix with $q(Rv) = D^2 q(v)$, then $Rv_0$ represents $D^2 M$. There are many such matrices when $D$ has suitable prime factors, and one of them has to work.

Whether $Rv_0$ works depends on little information about $v_0$:

- the congruences depend only on $v_0$ modulo a small number, here 12;
- the inequalities are linear, so they hold on a whole cone once they hold on its three edges.

By changing signs, and for the sphere also permuting coordinates, we may assume that $v_0$ lies in one fixed cone. We cut that cone into smaller ones, and for each small cone give a list of matrices that satisfy the inequalities on its edges. It remains to check that for every residue class some matrix in the list gives the right congruences. This is a finite computation, and it proves a statement about infinitely many $N$.

### 4.3 An example / 例子

Take $N = 7812$. Then $6N + 3 = 46875 = 125^2 \cdot 3$, so $D = 125$ and $M = 3$. The vector $(U,W,V) = (1,1,0)$ represents $3 = 1^2 + 2 \cdot 1^2$. One matrix in the Lean certificate is

```math
R = \begin{pmatrix} -55 & 156 & 36 \\ 30 & -1 & 144 \\ 60 & 48 & -37 \end{pmatrix}, \qquad R \begin{pmatrix} 1 \\ 1 \\ 0 \end{pmatrix} = \begin{pmatrix} 101 \\ 29 \\ 108 \end{pmatrix} .
```

Indeed $101^2 + 2 \cdot 29^2 + 3 \cdot 108^2 = 46875$. Now $U + 3V = 425 = 6 \cdot 71 - 1$, $V - U = 7 = 4 \cdot 2 - 1$, and $W = 29 = 3 \cdot 10 - 1$, so $x = 71$, $y = 2$, $w = 10$, and

```math
p_5(71) + p_6(2) + p_8(10) = 7526 + 6 + 280 = 7812 .
```

The full certificate has 128 matrices, 8 for each of 16 cones, and covers 96 residue classes. It proves that every number $15625k + 7812$ is a sum $p_5(x) + p_6(y) + p_8(w)$. The representation needed for each $k$ is that of $M = 3(2k+1)$, which the last theorem in Table 4 provides.

### 4.4 The instances / 五个实例

Table 5 lists the progressions proved in this way. In each row, substituting $N = D^2 k + c$ into the third column gives $D^2 M$.

**Table 5.** Progressions $D^2 k + c$ proved by rotation covers. / 由旋转覆盖证明的等差数列

| Summands | Form | Value | $D$ | $c$ | $M$ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $p_5, p_6, p_8$ | $U^2 + 2W^2 + 3V^2$ | $6N + 3$ | $125 = 5^3$ | 7812 | $3(2k+1)$ |
| $p_8, p_{10}, p_{11}$ | $X^2 + 2Y^2 + 3Z^2$ | $144N + 227$ | $11951 = 17 \cdot 19 \cdot 37$ | 82323549 | $144k + 83$ |
| $p_6, p_7, p_8$ | $S^2 + T^2 + U^2$ | $60N + 41$ | $299 = 13 \cdot 23$ | 61090 | $60k + 41$ |
| $p_5, p_6, p_7$ | $2X^2 + 5Y^2 + 10Z^2$ | $120N + 47$ | $1309 = 7 \cdot 11 \cdot 17$ | 671113 | $120k + 47$ |
| $p_4, p_5, p_6$ | $S^2 + T^2 + U^2$ | $2(6N + 1)$ | 13 values of $d$ | $(d^2-1)/6$ | $2(6k + 1)$ |

The third and fourth rows are Theorem D. The last row is Theorem F (ii).

**简体中文。** 配方把三个多边形数之和化为带权的三平方和；反之，只要坐标满足若干同余条件且非负，就能还原出自然数 $x_i$。表示定理给出的向量未必满足这些条件，因此我们利用相似变换获得更多候选：若 $6N + 3 = D^2 M$， $v_0$ 表示 $M$，且 $R$ 满足 $q(Rv) = D^2 q(v)$，则 $Rv_0$ 表示 $D^2 M$。同余条件只依赖于 $v_0$ 模一个小整数的剩余；不等式是线性的，在锥的三条棱上成立即在整个锥上成立。因此，对每个小锥与每个剩余类检验有限个矩阵，就能证明关于无穷多个 $N$ 的命题。上文的例子取 $N = 7812$、 $D = 125$、 $M = 3$，可手工核对 $p_5(71) + p_6(2) + p_8(10) = 7812$。完整证书含 128 个矩阵、16 个锥与 96 个剩余类。表 5 汇总由此证明的各等差数列，其中第三、四行即定理 D，末行即定理 F（二）。

## 5. Conjecture 2 for all $m \ge 4$ / 一切 $m \ge 4$ 的猜想 2

A rotation cover handles one residue class modulo $D^2$. In Conjecture 2 there are summands left over, and these move an arbitrary $n$ into that class.

### 5.1 The case $m = 4$ / 情形 $m = 4$

We need $n = p_5(x) + p_6(y) + p_7(z) + p_8(w)$. The proof has three steps.

**Large $n$.** The function $p_7(z) = z(5z-3)/2$ is a bijection modulo every power of 5, because its derivative $5z - 3/2$ is congruent to 1 modulo 5. So there is $z < 5^6 = 15625$ with $p_7(z) \equiv n - 7812 \pmod{15625}$. If $n \ge p_7(15624) + 7812 = 610257816$, then $n - p_7(z)$ is a number $15625k + 7812$ with $k \ge 0$, and Section 4.3 writes it as $p_5(x) + p_6(y) + p_8(w)$.

**Middle range.** For $1118 \le n \le 610257816$, subtract the largest $p_7(z)$ that leaves at least 1118. Consecutive values of $p_7$ in this range differ by at most 78121, so the rest is at most 79239. It is then enough that every number from 1118 to 79239 is a sum $p_5(x) + p_6(y) + p_8(w)$. The kernel checks this from a table.

**Small $n$.** The same table covers every $n \le 1117$ except 4, 25, 82, 95, 130, 164, 206, and 1117. For these eight numbers we give four summands with $z = 1$ directly.

**简体中文。** 需证 $n = p_5(x) + p_6(y) + p_7(z) + p_8(w)$。（一） $n$ 较大时： $p_7$ 模 5 的任意次幂为双射，故可取 $z < 15625$ 使 $n - p_7(z) \equiv 7812 \pmod{15625}$；当 $n \ge 610257816$ 时，差为 $15625k + 7812$，由上一节可写成 $p_5 + p_6 + p_8$。（二）中间范围：减去使余数不小于 1118 的最大 $p_7(z)$，余数至多为 79239，而 1118 至 79239 的每个数均由内核查表验证。（三） $n \le 1117$ 时同一张表仍适用，仅有 8 个例外，逐一给出 $z = 1$ 的表示。

### 5.2 The cases $m = 5, 6, 7$ / 情形 $m = 5, 6, 7$

The same three steps work, with more free summands.

For $m = 5$ the summands are $p_6, \dots, p_{10}$. The progression $299^2 k + 61090$ is covered by $p_6 + p_7 + p_8$, and the values of $p_9(x) + p_{10}(y)$ reach every residue class modulo $299^2$.

For $m = 6$ and $m = 7$ the summands are $p_7, \dots, p_{12}$ and $p_8, \dots, p_{14}$. Both lists contain 8, 10, and 11, and also 9 and 12. One progression therefore serves both cases: $11951^2 k + 82323549$ is covered by $p_8 + p_{10} + p_{11}$, and $p_9(x) + p_{12}(y)$ reaches every residue class modulo $11951^2$. This settles all $n$ above about $1.73 \times 10^{17}$. Below that, we start from a table of small cases and add one summand at a time. Each new summand raises the covered range roughly to its square, so three steps reach $5.8 \times 10^{17}$ for $m = 6$ and $8.1 \times 10^{17}$ for $m = 7$.

**简体中文。** $m = 5, 6, 7$ 仍用同样三步，只是自由项更多。 $m = 5$ 时， $p_6 + p_7 + p_8$ 覆盖 $299^2 k + 61090$，而 $p_9 + p_{10}$ 遍历模 $299^2$ 的全部剩余类。 $m = 6$ 与 $m = 7$ 共用一个等差数列： $p_8 + p_{10} + p_{11}$ 覆盖 $11951^2 k + 82323549$， $p_9 + p_{12}$ 遍历模 $11951^2$ 的全部剩余类，由此处理约 $1.73 \times 10^{17}$ 以上的一切 $n$。以下的部分从小范围的表出发逐次添加一个加项，每次大致把覆盖范围平方，三步即可越过该界。

### 5.3 The cases $m \ge 8$ / 情形 $m \ge 8$

For $m \ge 8$ no rotation cover is needed. Pair the summands from the outside inwards. For $0 \le i < m$,

```math
p_{m+1+i}(x) + p_{2m-i}(x) = (3m-3)\,T_x + 2x .
```

The right side does not depend on $i$. Four such pairs use eight summands, which is why the argument starts at $m = 8$. With inputs $x_1, \dots, x_4$ they add up to

```math
(3m-3)(T_{x_1} + T_{x_2} + T_{x_3} + T_{x_4}) + 2(x_1 + x_2 + x_3 + x_4) ,
```

and the lemma in Section 3.3 lets us prescribe both sums within its limits. Two of the remaining $m - 8$ summands take the input 0 or 2, the others take 0 or 1, and together they fill the gaps. This proves Conjecture 2 for $m \ge 13$ and $n \ge 650(3m-3)$. Smaller $n$ are covered by the bounds in Section 5.5 when $m \ge 20$, and by tables for $8 \le m \le 19$. For $m \ge 20$ no table is needed.

**简体中文。** $m \ge 8$ 时无需旋转覆盖。将加项由外向内配对，有 $p_{m+1+i}(x) + p_{2m-i}(x) = (3m-3)T_x + 2x$，右端与 $i$ 无关。四对共用八个加项，这正是论证从 $m = 8$ 开始的原因；第 3.3 节的引理可同时指定 $\sum T_{x_i}$ 与 $\sum x_i$，其余加项取很小的值以填补空隙。由此得到 $m \ge 13$、 $n \ge 650(3m-3)$ 的情形；较小的 $n$ 在 $m \ge 20$ 时由第 5.5 节的界处理，在 $8 \le m \le 19$ 时由表处理。

### 5.4 The equivalence / 等价定理

Theorem A leaves only $m = 3$, where Conjecture 2 asks for $n = p_4(x) + p_5(y) + p_6(z)$. Since $p_4(x) = x^2$, this is Conjecture 1, and Theorem B follows.

**简体中文。** 定理 A 之后只剩 $m = 3$，此时猜想 2 要求 $n = x^2 + p_5(y) + p_6(z)$，即猜想 1，由此得到定理 B。

### 5.5 Bounds used along the way / 中间界

Before Theorem A was complete, the project proved Conjecture 2 for ranges of $n$ depending on $m$. Some of these are still used in the proof: $n \le m(m+1)$ for all $m > 2$, and $n \le \lfloor m^5/32 \rfloor$ for $m \ge 40$. Others are superseded and remain in the files as separate theorems: $n \le m^3$ for $m \ge 14$, and, for every $t \in \mathbb{N}$,

```math
n \le 4m \lfloor m/8 \rfloor^{2^t} \qquad \text{whenever } m \ge \max\bigl(128,\, 16(4t+10)^2\bigr) .
```

The last bound improves an earlier one, $32m \lfloor m/64 \rfloor^{2^t}$, by a factor of about $8^{2^t - 1}$, which is 8, 512, and 2097152 for $t = 1, 2, 3$. All of them come from one idea. If three summands with a small remainder cover an interval, adding one more summand covers a much longer interval, because consecutive values of $p_k$ are close together compared with their size.

**简体中文。** 在定理 A 完成之前，项目已对依赖于 $m$ 的范围证明了猜想 2。其中 $n \le m(m+1)$（ $m > 2$）与 $n \le \lfloor m^5/32 \rfloor$（ $m \ge 40$）仍用于最终证明； $n \le m^3$（ $m \ge 14$）与上式的塔形界已被定理 A 取代，仅作为独立定理保留。后者比旧界 $32m \lfloor m/64 \rfloor^{2^t}$ 约大 $8^{2^t-1}$ 倍，即 $t = 1, 2, 3$ 时分别为 8、512 与 2097152 倍。

## 6. Conjecture 4 for $n \le m(m+3)$ / $n \le m(m+3)$ 的猜想 4

Put $Q = T_{x_1} + T_{x_2} + T_{x_3}$. Since $p_{m+i}(x) = (m+i-2)T_x + x$,

```math
p_{m+1}(x_1) + p_{m+2}(x_2) + p_{m+3}(x_3) = (m-1)Q + (T_{x_2} + 2T_{x_3}) + (x_1 + x_2 + x_3) .
```

Gauss's theorem provides a triple for every $Q$. The remainder $r$ may take $m - 2$ consecutive values, so each triple covers an interval of $m - 2$ numbers. Permuting the triple changes only the middle term. And since $T_0 = T_1 = 0$, replacing an input 0 by 1 raises the sum by exactly 1 without changing $Q$. Each level $Q$ therefore gives several overlapping intervals, and the task is to show that the intervals for $Q$ and $Q + 1$ meet.

They fail to meet when the triple is badly unbalanced. An argument modulo 3 replaces such a triple by another one with the same $Q$, and shows that a sufficiently balanced triple exists for every $Q \ge 4$. This proves the range $n \le m(m+2)$. The remaining levels, up to $m(m+3)$, are treated one by one, with separate checks for small $m$. One number is still missed when $m = T_a$, and it is represented directly:

```math
p_{m+1}(a) + p_{m+2}(3) = m^2 + 2m + a + 3 .
```

The files also contain infinite families for Conjecture 4 beyond this range, such as the intervals from $3mT_k + 3k$ to $3mT_k + 3k + m - 3$ for every $k$.

**简体中文。** 记 $Q = T_{x_1} + T_{x_2} + T_{x_3}$，则三项之和为 $(m-1)Q + (T_{x_2} + 2T_{x_3}) + (x_1 + x_2 + x_3)$。高斯定理对每个 $Q$ 给出三元组；余项 $r$ 可取 $m - 2$ 个相邻值，故每个三元组覆盖一段区间。置换三元组只改变中间项；又因 $T_0 = T_1 = 0$，把输入 0 换成 1 恰使和增加 1 而不改变 $Q$。关键在于证明相邻层 $Q$ 与 $Q + 1$ 的区间相接。三元组极不平衡时区间可能不相接；模 3 的论证表明，对每个 $Q \ge 4$ 都存在足够平衡的三元组，由此得到 $n \le m(m+2)$。直至 $m(m+3)$ 的其余各层逐一处理，较小的 $m$ 另行检验； $m = T_a$ 时仍漏掉一个数，由上式直接表示。

## 7. Conjecture 1 / 猜想 1

Writing $n = x^2 + p_5(y) + p_6(z)$ amounts to finding a point on the sphere

```math
s^2 + t^2 + u^2 = 2(6n+1)
```

that satisfies certain congruences and lies in a certain cone. Because $x^2 = (-x)^2$, one of the three sign conditions can be dropped. The three-square theorem always supplies some point on the sphere.

### 7.1 Square divisors / 平方因子

If $d^2$ divides $6n+1$, Section 4 applies with $D = d$. We give rotation covers for 13 values of $d$, which proves Theorem F (ii). The set of such $n$ has density above 1%. The formal statement is an exact lower bound from the first two terms of inclusion and exclusion, about 1.01318%.

**简体中文。** 写出 $n = x^2 + p_5(y) + p_6(z)$ 等价于在球面 $s^2 + t^2 + u^2 = 2(6n+1)$ 上找到满足若干同余条件并位于某个锥内的点。若 $d^2 \mid 6n+1$，可直接应用第 4 节的方法；我们对 13 个 $d$ 给出旋转覆盖，所得 $n$ 的密度超过 1%。

### 7.2 Walking on one sphere / 同一球面上的游走

When $6n+1$ has no square divisor greater than 1, for instance when it is prime, there is no smaller sphere to start from. Instead we move between points of the same sphere. Let $A$ be an integer matrix with $A^{\mathsf T} A = p^2 I$. Then $A/p$ is a rotation with rational entries. It sends an integer point $v$ to an integer point when $v$ lies in the right residue classes modulo $p$, and such classes can occur only when $-2(6n+1)$ is a square modulo $p$. This is the source of the conditions in Theorem F (i).

To each point we attach a **state**: its class modulo 36 and its direction modulo 5 and modulo 13. There are $15 \cdot 91 = 1365$ possible pairs of directions. For each state we list rotations whose image lies in the target cone. Most states are settled at once; others need several moves. Linear inequalities describe the points that escape every listed move, and a Farkas certificate shows that there are none. This works for 1270 pairs directly and for 1351 after at most four further rounds.

The last 14 pairs cannot be settled in this way. The sphere for $n = 11$, with $2(6n+1) = 134$, is an obstruction. Here a third prime helps. For $p \in \lbrace 7, 29, 37, 41\rbrace$ the same test succeeds on the remaining pairs combined with the directions modulo $p$, 28378 cases in total. One such prime is enough, hence the words "at least one of" in Theorem F (i).

An earlier and simpler walk uses the primes 5, 7, and 13 together and covers $36/455 \approx 7.9$% of all $n$. Combined with Dirichlet's theorem, it gives infinitely many primes of the form $6n+1$ with $a(n) > 0$ (`conjecture1_infinitely_many_primes`).

**简体中文。** 当 $6n+1$ 无平方因子（例如为素数）时，没有更小的球面可作起点，于是改在同一球面上移动。若整数矩阵 $A$ 满足 $A^{\mathsf T} A = p^2 I$，则 $A/p$ 是有理旋转；当 $v$ 位于适当的模 $p$ 剩余类时，它把整点变为整点，而这样的剩余类仅当 $-2(6n+1)$ 为模 $p$ 平方剩余时才可能出现，这就是定理 F（一）中条件的来源。每个点的状态由其模 36 的类以及模 5、模 13 的方向组成，方向对共 $15 \cdot 91 = 1365$ 个。其中 1270 个可直接处理，再经至多四轮可达 1351 个。余下 14 个受 $n = 11$ 的球面阻碍，需借助第三个素数 $p \in \lbrace 7, 29, 37, 41\rbrace$，共检验 28378 种情形。另有使用素数 5、7、13 的较简单游走，覆盖约 7.9% 的 $n$；结合 Dirichlet 定理可得，存在无穷多个形如 $6n+1$ 的素数使 $a(n) > 0$。

### 7.3 What the densities mean / 密度的含义

The condition in Theorem F (i) depends only on $n$ modulo $20016815 = 5 \cdot 7 \cdot 13 \cdot 29 \cdot 37 \cdot 41$. Lean counts the residue classes exactly and finds 3408132 of them, a proportion of $37452/219965 \approx 17.03$%. Among the classes in which $6n+1$ is coprime to the modulus, the proportion is exactly $15/64$. By the prime number theorem for arithmetic progressions, the same proportion, about 23.4%, holds among the primes of the form $6n+1$. That last step is standard, but it is not formalized here: the Lean theorem counts residue classes, not primes.

**简体中文。** 定理 F（一）的条件只依赖于 $n$ 模 20016815 的剩余。Lean 精确计数得 3408132 个剩余类，比例为 $37452/219965 \approx 17.03$%；在 $6n+1$ 与模互素的剩余类中，比例恰为 $15/64$。由等差数列的素数定理，该比例（约 23.4%）同样适用于形如 $6n+1$ 的素数；这一步是标准结论，但本项目没有将其形式化，Lean 定理计数的是剩余类而非素数。

## 8. Conjectures 3 and 5 / 猜想 3 与猜想 5

**Conjecture 3.** For $1 \le k \le 100$ we give an explicit $n$ with $a(n) = k$; the largest is $n = 14696$. The definition of $a$ is a triple sum and is far too slow to evaluate directly. For $k \ge 31$ we supply, for each pair $(y, z)$, the integer square root of $n - p_5(y) - p_6(z)$, and the kernel checks it by comparing squares. That $a$ is unbounded follows from the pigeonhole principle: the number of triples with a bounded sum grows faster than the bound.

**Conjecture 5.** The conjecture is false at $m = 33$, as shown in PR `#15250` [4]. This does not affect Theorem D, which concerns $m = 4$ and $m = 5$ on single progressions. For $m = 3$, Conjecture 5 for a given $n$ is the same as Conjecture 1, so Theorem F applies to it. The files also contain further identities of the kind in Table 5, for $m = 7$ and for the values $m = 2w^2 + v^2$ with $2w^2 - v^2 = \pm 1$. They are not used in the main results.

**简体中文。** 猜想 3：对 $1 \le k \le 100$ 给出使 $a(n) = k$ 的显式 $n$，最大为 14696；为避免直接计算三重和，我们为每对 $(y, z)$ 提供经检验的平方根。 $a$ 的无界性由鸽巢原理得出。猜想 5：该猜想在 $m = 33$ 时不成立（PR `#15250` [4]），但不影响定理 D，后者只涉及 $m = 4$、 $m = 5$ 的单个等差数列。 $m = 3$ 时，对给定的 $n$，猜想 5 与猜想 1 相同，故定理 F 适用。

## 9. Making computations small enough for the kernel / 适合内核的计算

The development does not use `native_decide`, which would add the Lean compiler to the trusted code. Every finite check is carried out by the kernel, and this shaped the design. Five practices mattered most.

1. **Check, do not search.** Python finds the matrices, witnesses, and weights. Lean contains only the data and a proof that the checking function is correct. An error in the search can make a proof fail, but it cannot make a false statement pass.
2. **Use plain recursion.** Checking functions recurse directly on lists. Functions defined by well-founded recursion, with `termination_by`, unfold badly in the kernel and were avoided.
3. **Pack the data.** The kernel handles large numerals quickly and long lists slowly. In the base table for $m = 4$, each numeral holds 200 witnesses of 21 bits.
4. **Split the work.** Large checks are divided into modules that build in parallel, for memory as much as for time. The walk in Section 7.2 uses 13 such parts.
5. **Work in the smallest modulus first.** In the walk for 5, 7, and 13, most slots close modulo 12, and only the rest are refined to modulus 36. By the project's count this reduced the cases to check by a factor of about 700.

**简体中文。** 本项目不使用 `native_decide`，以免把 Lean 编译器纳入可信代码；所有有限检验均由内核完成。最重要的五点经验是：（一）只检验、不搜索：矩阵、见证与权重由 Python 求得，Lean 只含数据与检验函数的正确性证明，搜索出错只会使证明失败，不会使假命题通过；（二）检验函数使用结构递归，避免 `termination_by`；（三）把数据压缩进大整数，例如 $m = 4$ 的基表中每个数字含 200 个 21 位见证；（四）把大型检验拆分为可并行编译的模块；（五）先用最小的模处理，仅对剩余情形细化。

## 10. What has been verified / 验证范围

### 10.1 Checks / 检验

The development has 49 proof modules with 34436 lines. Continuous integration on GitHub builds all of them with warnings treated as errors, rejects `sorry` and `native_decide`, and prints the axioms of 157 named theorems. Each depends on at most `propext`, `Classical.choice`, and `Quot.sound`. The file `Challenge.lean` restates 18 main theorems without proofs, so that an independent tool can compare them with the proved versions in `Solution.lean`. Its `sorry` placeholders are intended, and no proof depends on them.

Python scripts test the certificate files separately (12 tests). They are a cross-check and not part of any proof.

### 10.2 Dependence on analysis / 对分析的依赖

We traced which parts of Mathlib each theorem uses. The proofs that separate the forms in Section 3.2 do not use real numbers. Every representation theorem in Table 4 uses Dirichlet's theorem, whose proof in Mathlib uses real and complex analysis. The theorems on three squares, on three triangular numbers, and on polygonal numbers also use Minkowski's theorem. Theorems A and B and both walks in Section 7.2 inherit both. The `README` has a table by theorem.

### 10.3 AI assistance and review / AI 协助与审阅

The proofs were developed with assistance from **Gemini** and **Google Antigravity**, which were used for numerical searches, drafting, and refactoring, under human direction. **Claude Code** later assisted with the text of this paper, the metadata, and the dependency trace; it did not write or change any proof in `proofs/`. No independent human expert has reviewed the formalization. The Lean kernel guarantees that the theorems follow from the axioms. It does not guarantee that the statements express the intended mathematics, so readers should check the definitions, which are short.

**简体中文。** 本项目含 49 个证明模块，共 34436 行。GitHub 持续集成以警告即错误的方式编译全部模块，拒绝 `sorry` 与 `native_decide`，并列出 157 个定理所依赖的公理，均不超出 `propext`、`Classical.choice` 与 `Quot.sound`。`Challenge.lean` 仅陈述 18 个主要定理供独立工具比对，其中的 `sorry` 为有意占位，任何证明都不依赖它们。依赖追踪表明：第 3.2 节区分二次型的证明不使用实数；表 4 中的各表示定理均使用 Dirichlet 定理，从而依赖实分析与复分析；三平方和、三个三角形数与多边形数定理还使用 Minkowski 定理；定理 A、B 与两种游走同时继承二者。证明在人工指导下借助 **Gemini** 与 **Google Antigravity** 完成；**Claude Code** 其后协助修订本文文字、元数据与依赖追踪，未编写或改动 `proofs/` 中的任何证明。尚无独立专家审阅本形式化。内核保证定理由公理推出，但不保证命题表述符合原意，读者应自行核对简短的定义。

## 11. Related work and open problems / 相关工作与未解问题

**Sun's conjectures.** Sun [2] proved that every natural number is $x^2 + p_5(y) + p_6(z)$ when $y$ and $z$ may be negative integers; Conjecture 1 asks for natural numbers. The `open-math-agents` project [4] has formal proofs in Lean 4 of Conjecture 2 for $m \ge 4$ (PRs `#16279`, `#27384`, `#95512`, `#110140`, `#110705`, `#239245`), the counterexample to Conjecture 5, partial results on Conjecture 1 (Table 2), and a quadratic range for Conjecture 4 (PR `#292832`). Its description of PR `#16279` shows that the earlier proof of Conjecture 2 also uses the form $X^2 + 2Y^2 + 3Z^2$, for $m = 8, 9, 10$. According to PR `#288559`, Conjecture 1 has also been checked for all $n \le 10^9$.

**Classical theorems.** The three-square and polygonal number theorems were formalized earlier in Isabelle/HOL [12] and in Lean 4 [13, 14]; PR `#211303` [15] proves the harder direction of the three-square theorem. Full characterizations of $X^2 + 2Y^2 + 3Z^2$ were given in Lean 4 by Kitamura [16] and by Kominers [17]. PRs `#342411` and `#334339` [15] prove regularity of 95 diagonal forms of Jones and Pall, including both forms in Table 4, and `atlas-lean` PR `#32145` [18] treats related forms. Our theorems on these two forms cover only the congruence classes stated, which are the ones needed here. They are also available in a separate package [19]. For the theory of such forms see Dickson [11].

**Open problems.** Conjecture 1 remains open when $6n+1$ is a square modulo 35 and modulo 13 and has no square divisor greater than 1. By Theorem B, it is all that is left of Conjecture 2. Conjecture 4 is open above the ranges in Table 2. For Conjecture 5, the question is now for which $m$ it holds.

**简体中文。** 孙智伟 [2] 证明了允许 $y$、 $z$ 取负整数时的表示定理，猜想 1 则要求自然数。`open-math-agents` 项目 [4] 已在 Lean 4 中形式化 $m \ge 4$ 的猜想 2、猜想 5 的反例、猜想 1 的部分结果以及猜想 4 的一个二次范围；据其说明，猜想 1 已对一切 $n \le 10^9$ 得到验证。三平方和定理与多边形数定理此前已在 Isabelle/HOL [12] 与 Lean 4 [13, 14] 中形式化； $X^2 + 2Y^2 + 3Z^2$ 的完整刻画见 Kitamura [16] 与 Kominers [17]；PR `#342411` 与 `#334339` [15] 证明了包括本文两个型在内的 95 个对角型的正则性。本文关于这两个型的定理仅覆盖所需的同余类。未解问题： $6n+1$ 模 35 与模 13 均为平方且无平方因子时的猜想 1（由定理 B，这也是猜想 2 仅剩的部分）；超出表 2 所列范围的猜想 4；以及猜想 5 究竟对哪些 $m$ 成立。

## 12. Status of this version / 版本状态

This is the archival description of version 10.1. The text was reorganized on January 1, 2027, by topic instead of by project phase; the proofs are those of December 31, 2026. The project history is in `docs/Chronological Research.md`. The earlier Palomar Registry submission of version 5.0.0 was withdrawn, and issue `#12029` of `formal-conjectures` is closed.

**简体中文。** 本文是 v10.1 的存档说明。文字于 2027 年 1 月 1 日由按阶段编排改为按主题编排，证明仍为 2026 年 12 月 31 日版本。项目历程见 `docs/Chronological Research.md`。早期 v5.0.0 的 Palomar 提交已撤回，`formal-conjectures` 的 `#12029` 已关闭。

---

## References / 参考文献

1. Z.-W. Sun, *OEIS A160324*, On-Line Encyclopedia of Integer Sequences (2009). <https://oeis.org/A160324>
2. Z.-W. Sun, *On universal sums of polygonal numbers*, Sci. China Math. **58** (2015), 1367–1396; arXiv:0905.0635 (2009). <https://arxiv.org/abs/0905.0635>
3. Google DeepMind, *formal-conjectures*, file `FormalConjectures/OEIS/160324.lean`, commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768`. Pull request `#10965` on Conjecture 5 was approved on Dec 23, 2026, and had not been merged on Jan 1, 2027. <https://github.com/google-deepmind/formal-conjectures>
4. `lefttosolve2/open-math-agents`, Lean 4 proofs for OEIS A160324. Conjecture 2: PRs `#16279`, `#27384` (Nov 28, 2026), `#95512` (Nov 30), `#110140`, `#110705`, `#239245` (Dec 10). Conjecture 5: PR `#15250` (Nov 28). Conjecture 1: PRs `#288559` (Dec 15) and `#409735` (Dec 30). Conjecture 4: PR `#292832` (Dec 31). <https://github.com/lefttosolve2/open-math-agents>
5. Y. Yu, *Sun's Polygonal Number Conjecture Holds for All* $m \ge 22$, Zenodo (Dec 3, 2026). <https://doi.org/10.5281/zenodo.24769126>
6. Y. Yu, *Sun's Polygonal Number Conjecture Holds for* $m \ge 3$ *and* $0 \le n \le \max\lbrace m(m+1), cm^{2+\eta}\rbrace$, Zenodo (Dec 3, 2026). <https://doi.org/10.5281/zenodo.24803509>
7. `Ranbaixin/a160324-square-divisors`, Lean proofs for square divisors (Dec 2026). <https://github.com/Ranbaixin/a160324-square-divisors>
8. The mathlib Community, *Mathlib4* (`v4.36.0`). <https://github.com/leanprover-community/mathlib4>
9. N. C. Ankeny, *Sums of three squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
10. M. B. Nathanson, *A short proof of Cauchy's polygonal number theorem*, Proc. Amer. Math. Soc. **99** (1987), 22–24.
11. L. E. Dickson, *Modern Elementary Theory of Numbers*, University of Chicago Press (1939).
12. Archive of Formal Proofs (Isabelle/HOL), entries `Three_Squares` and `Polygonal_Number_Theorem`. <https://www.isa-afp.org/entries/Three_Squares.html>, <https://www.isa-afp.org/entries/Polygonal_Number_Theorem.html>
13. `arclabs561/geometry-of-numbers`, Lean 4 proofs of three-square and polygonal number results. <https://github.com/arclabs561/geometry-of-numbers>
14. J. P. Traverso Gianini, Lean 4 proof of the three-square theorem, Palomar Registry entry `PALOMAR-2026-11-07-000011`. <https://palomar-registry.org/entry?id=PALOMAR-2026-11-07-000011&version=1>
15. `lefttosolve2/open-math-agents`, Lean 4 proofs on classical ternary forms: PR `#211303` (three squares, sufficiency; Dec 6, 2026); PRs `#342411` (Dec 23) and `#334339` (Dec 30) (regularity of 95 Jones–Pall forms; the final statement of `#342411` uses 90 of them). <https://github.com/lefttosolve2/open-math-agents>
16. K. Kitamura, `lean-eval-conway-schneeberger-fifteen` (Aug 2, 2026). <https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen>
17. S. D. Kominers, *A Fibonacci Analogue of the Fifteen Theorem*, Hexagon 2611.00357 (Nov 2026). <https://hexagonmath.org/2611.00357v1>. Lean 4 code: <https://github.com/scduko/Fibonacci-Universality-Criterion>
18. `facebookresearch/atlas-lean`, PR `#32145` (Dec 11, 2026). <https://github.com/facebookresearch/atlas-lean/pull/32145>
19. J. Yong Kah Fai (`yongkahfai`), *ClassicalNumberTheory* (`v0.2.1`, 2026). <https://github.com/yongkahfai/lean-classical-number-theory>, Concept DOI <https://doi.org/10.5281/zenodo.25778091>

---

# Appendices / 附录

## A. Proof modules / 证明模块

The 49 modules are in `proofs/`. Names omit the common prefix `OeisA160324_`.

**Table 6.** Proof modules by topic. / 按主题列出的证明模块

| Topic | Section | Modules | Count | Lines |
| :--- | :--- | :--- | :--- | :--- |
| Classical theorems | 3 | `CauchyPolygonal`, `DicksonRegular2510`, `GaussEureka`, `LegendreThreeSquares`, `RegularForm123`, `RegularForm123_ThreeMulOdd` | 6 | 4690 |
| Conjecture 2 for $m \ge 4$ | 5 | `Conjecture2AllLargeM`, `Conjecture2M4Complete`, `Conjecture2M5Complete`, `Conjecture2M6M7Complete`, `Conjecture2M4Base_S1` to `Conjecture2M4Base_S4` | 8 | 7655 |
| Conjecture 4 and early bounds | 6 | `MultiLayer`, `Quadratic`, `SuperQuadratic`, `Target1` | 4 | 3768 |
| Conjecture 1: square divisors | 7.1 | `OnePercentDensity`, `SquareDivisors` | 2 | 4349 |
| Conjecture 1: walk for 5, 7, 13 | 7.2 | `SplitWalk5713`, `SplitWalkCore`, `SplitWalkW4_S1` to `SplitWalkW4_S4` | 6 | 4093 |
| Conjecture 1: walk for 5, 13 | 7.2 | `SplitWalk513Core`, `SplitWalk513WStar`, `SplitWalk513_7_29_37_41`, `SplitWalk513_K29`, `SplitWalk513_K37`, `SplitWalk513_K41`, `SplitWalk513_K7`, `SplitWalk513W4_S1` to `SplitWalk513W4_S13` | 20 | 7659 |
| Conjectures 3 and 5 | 8 | `EllipsoidAndC3`, `M4PositiveDensity`, `M5PositiveDensity` | 3 | 2222 |
| **Total** |  |  | 49 | 34436 |

## B. Certificate files / 证书文件

These JSON files in `certificates/` record the numerical searches. The proofs do not read them; the data that the proofs need is inside the Lean files.

**Table 7.** Main certificate files. / 主要证书文件

| File | Content |
| :--- | :--- |
| `phase11_split_walk_513.json` | Walk for 5 and 13 with 7, 29, 37, 41: 1365 pairs of directions, 110685 matrices modulo 12 and 3942 modulo 36, 28378 triples, 50 Farkas certificates |
| `phase10_m4_c2_recon.json` | $m = 4$: cover for $D = 125$ and the base table up to 79239 |
| `phase9b_m67_recon.json` | $m = 6, 7$: cover for $D = 11951$ with 96 matrices and 288 residue classes |
| `phase8_split_walk_5713.json` | Walk for 5, 7, and 13: 38220 states |
| `colab_phase7_recon.json` | Covers for 13 square divisors (1047 matrices) and witnesses for Conjecture 3 |
| `colab_phase7b_m5_probe.json` | $m = 5$: cover for $D = 299$ with 388 matrices |
| `colab_phase7c_m4_probe.json` | $m = 4$, Conjecture 5: cover for $D = 1309$ with 140 matrices and 384 residue classes |
| `colab_phase6_recon.json` | The chain of 291 steps for Cauchy's theorem |
| `colab_phase5_multilayer_recon.json` | Range tests for Conjecture 4 and densities for six square divisors |
| `colab_phase8_mysteries.json` | A scan for congruence obstructions to Conjecture 5. It tests single moduli only and does not detect the failure at $m = 33$ |

## C. Audited theorems / 受审计定理

The table lists the 157 theorems whose axioms are printed in continuous integration. Names without a mark depend on `propext`, `Classical.choice`, and `Quot.sound`. A dagger marks those that do not use `Classical.choice`.

**Table 8.** The 157 audited theorems. / 157 个受审计定理

| Module | Theorems |
| :--- | :--- |
| `GaussEureka` | `sum_three_squares_of_mod_eight_eq_three`, `gauss_eureka` |
| `Target1` | `three_polygonal_decomp`†, `completing_the_square_int`, `weighted_three_squares_int`, `overlap_covers_interval`†, `overlap_covers_all_residues`†, `conjecture4_le_two_mul`†, `conjecture4_m3_le_40`†, `conjecture4_m4_le_40`†, `conjecture2At_of_conjecture4At`, `conjecture2_le_two_mul`, `conjecture2_m3_le_40`, `conjecture2_m4_le_40` |
| `Quadratic` | `gauss_eureka_canonical`, `eureka_step_overlap`, `conjecture4_le_three_mul_add_three`†, `conjecture4_quadratic`, `conjecture2_quadratic` |
| `SuperQuadratic` | `canonical_covers_of_six_perm`†, `tri_split_mod3`, `gauss_eureka_nonskew`, `conjecture4_beyond_quadratic`, `eureka_step_overlap_tight`, `conjecture4_tight_interval`, `conjecture2_cubic_exact`, `conjecture2_cubic`, `conjecture4_infinite_bands`†, `conjecture2_infinite_bands`, `conjecture4_unbounded`†, `conjecture2_unbounded`, `conjecture4_m3_nine_mul_sq_add_one`, `conjecture4_m3_three_mul_sq_sub`, `conjecture4_m3_diagonal`† |
| `SquareDivisors` | `m3_orthogonal_sphere_int`†, `m3_of_orthogonal_cone`, `sum_three_squares_of_two_mul_odd`, `euler_rot_norm_sq`, `conjecture4_m3_pos_density_49`, `conjecture4_m3_pos_density_35`, `conjecture2_m3_pos_density_49`, `conjecture2_m3_pos_density_35`, `exists_remainder_dvd_sq`, `conjecture2_buffer_extend`, `conjecture4_slack2_interval`, `conjecture2_quintic`, `eureka_step_overlap_general`, `conjecture2_degree_tower`, `conjecture1_exists_of_conjecture4At_three`, `conjecture1_of_conjecture4At_three`, `conjecture1_pos_density_49`, `conjecture1_pos_density_35` |
| `LegendreThreeSquares` | `sum_three_squares_of_mod_eight_eq_one_or_five`, `not_sum_three_squares_of_four_pow_mul_eight_add_seven`, `legendre_sum_three_squares_int_iff`, `legendre_sum_three_squares_iff` |
| `MultiLayer` | `rot3_tri_balance`, `skew_layer_bridged_by_neighbors`†, `conjecture4_beyond_quadratic_v4`, `conjecture2_cubic_sharpened`, `conjecture2_degree_tower_sharpened`, `conjecture4_of_rotation_cover_0split`, `conjecture4_of_rotation_cover_2split`, `conjecture1_of_rotation_cover_0split`, `conjecture1_of_rotation_cover_2split`, `conjecture4_m3_pos_density_31`, `conjecture4_m3_pos_density_43`, `conjecture4_m3_pos_density_53`, `conjecture4_m3_pos_density_55`, `conjecture2_m3_pos_density_31`, `conjecture2_m3_pos_density_43`, `conjecture2_m3_pos_density_53`, `conjecture2_m3_pos_density_55`, `conjecture1_pos_density_31`, `conjecture1_pos_density_43`, `conjecture1_pos_density_53`, `conjecture1_pos_density_55`, `conjecture1_of_dvd_union_phase5`, `conjecture1_union_density_gt_quarter_percent` |
| `CauchyPolygonal` | `cauchy_triangular`, `cauchy_square`, `nathanson_cauchy_lemma`, `cauchy_strong_large`, `cauchy_strong_small`†, `cauchy_polygonal_strong`, `cauchy_polygonal_number_theorem` |
| `EllipsoidAndC3` | `a_eq_aFast`, `conjecture3_le_30`, `conjecture3_a_unbounded`, `conjecture5_m3_of_dvd_union_phase5`, `conjecture5_infinite_diagonal`†, `conjecture5_unbounded`†, `cayley_ellipsoid_norm_eq`, `cayley_ellipsoid_vec_norm_eq`†, `m4_reduced_ellipsoid_int`, `m4_of_reduced_ellipsoid`, `conjecture5_m4_cayley_lift`, `conjecture5_m4_nondiagonal_family`, `conjecture5_cayley_lift_general`, `m5_orthogonal_sphere_int`, `m5_of_orthogonal_cone`, `m5_sphere_exists`, `conjecture5_m5_euler_lift` |
| `OnePercentDensity` | `conjecture1_pos_density_23`, `conjecture1_pos_density_25`, `conjecture1_pos_density_29`, `conjecture1_pos_density_37`, `conjecture1_pos_density_41`, `conjecture1_pos_density_47`, `conjecture1_pos_density_59`, `conjecture1_of_dvd_union_one_percent`, `conjecture5_m3_of_dvd_union_one_percent`, `conjecture1_bonf2_gt_one_percent`, `conjecture3_le_100` |
| `M5PositiveDensity` | `conjecture5_m5_pos_density_299`, `conjecture4_m5_pos_density_299`, `conjecture2_m5_pos_density_299` |
| `DicksonRegular2510` | `genus_2_5_10_represents_diag`, `dickson_2_5_10_of_mod_40` |
| `M4PositiveDensity` | `m4_regular_ellipsoid_int`, `m4_of_regular_cone`, `conjecture5_m4_pos_density_1309`, `conjecture4_m4_pos_density_1309`, `conjecture2_m4_pos_density_1309` |
| `Conjecture2M5Complete` | `poly9_add_poly10_surj_mod_89401`, `conjecture2_m5_all_nat`, `pell_orthogonal_sphere_identity`†, `m7_orthogonal_sphere_int`, `m7_sphere_exists` |
| `SplitWalkCore` | `m3_of_two_wall_cone`, `SplitWalk5713.tangent_line_sound` |
| `SplitWalk5713` | `conjecture5_m3_split_5_7_13`, `conjecture1_split_5_7_13`, `conjecture1_infinitely_many_primes` |
| `Conjecture2AllLargeM` | `symmetric_pairing_pair`†, `conjecture2_large_ge_13`, `conjecture2_all_m_ge_20`, `conjecture2_all_m_ge_8`, `conjecture2_m5_and_all_ge_8` |
| `RegularForm123` | `genus_1_2_3_represents_diag`, `regular_1_2_3_of_mod_24` |
| `Conjecture2M6M7Complete` | `subtriple_8_10_11_pos_density_11951`, `poly9_add_poly12_surj_mod_142826401`, `conjecture2_m6_all_nat`, `conjecture2_m7_all_nat`, `conjecture2_all_m_ge_5` |
| `RegularForm123_ThreeMulOdd` | `regular_1_2_3_of_three_mul_odd` |
| `Conjecture2M4Complete` | `subtriple_5_6_8_pos_density_125`, `poly7_surj_mod_15625`, `conjecture2_m4_all_nat`, `conjecture2_all_m_ge_4`, `conjecture2_iff_conjecture1` |
| `SplitWalk513_7_29_37_41` | `conjecture5_m3_split_5_13_killers_7_29_37_41`, `conjecture1_split_5_13_killers_7_29_37_41`, `conjecture2_m3_split_5_13_killers_7_29_37_41`, `conjecture1_split_5_13_nat_density`, `conjecture1_split_5_13_prime_density` |
