# Phase 7 (`v6.0` Pre-ITP-2027 Power-Up) Reconnaissance Report & Implementation Plan
# 第七阶段（`v6.0` ITP 2027 投稿前强化）Colab 侦察报告与实施蓝图

> **Status / 当前状态：** Reconnaissance complete on branch `phase7-v6` (`main` at `78a880c80cec61578941e7c83d8083a267f709b6` and all existing `.lean` files remain 100% untouched). Ready for human GO/NO-GO review before Phase 7 Lean 4 implementation.
> **Raw Certificate / 原始证书：** `certificates/colab_phase7_recon.json` (`404,577` bytes, SHA-256 `d725ebecbd224a8c43aa28933c0ded470fdfc6c8d57d2d438b14963bda19635d`, Colab runtime `10.89s`).
> **Reproducible Script / 可复现脚本：** `colab_jobs/sieve_phase7_recon.py` (`Python 3.13.18`, exact integer & `Fraction` arithmetic).
> **Public-Sharing Notice / 公开分享声明：** Contains zero local paths and zero private submission tracking links.

---

## 1. Executive Summary & Current `v5.0` Baseline / 摘要与 `v5.0` 基线

### English
As of commit `78a880c80cec61578941e7c83d8083a267f709b6` on `main`, **Conjecture-A160324 (`v5.0`)** consists of **9 verified Lean 4 (`v4.36.0`) proof modules** (`8,532` physical lines, **`103` `#print axioms`-audited theorems**, `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, default `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only), two standalone Mathlib4 PR artifacts (`SumThreeSquares_MathlibPR.lean`, `1,564` lines; `CauchyPolygonal_MathlibPR.lean`, `2,258` lines), a 14-page bilingual monograph (`docs/WHITEPAPER_A160324_BILINGUAL.pdf`), automated GitHub Actions CI, and a clean 11-theorem Palomar Registry submission bundle (`Challenge.lean`, `144` lines, `17` owned constants, `0` synthesized `._proof_*` helpers, `0` transitive constant mismatches). Palomar mechanical verification passed and the submission is awaiting automated editorial review.

This Phase 7 (`v6.0`) reconnaissance sprint quantitatively evaluated four high-impact pre-**ITP 2027** upgrades (LIPIcs, 15 pages excl. refs, lightweight double-blind; **Abstract: Feb 8, 2027 AoE**; **Full Paper: Feb 15, 2027 AoE**):

| Probe | Target Upgrade | Key Quantitative Finding | Decision |
| :---: | :--- | :--- | :---: |
| **A** | `conjecture5` ($r = 0$) positive density at $m = 5$ & $m = 4$ | `m = 5`: `42.9%–48.2%` under `cap = 35` (`4tri`); unlimited-cap check proves **no congruence obstruction** (`CRT4=24/24`, `CRT3=12/12`, `CRT5=30/30`), with `d = 119` reaching `91.20%` (`131` mats). `m = 4`: exact **`CRT8 = 50.0%` obstruction** + missing Mathlib anisotropic seed theorem. | **`m = 4`: NO-GO**<br>**`m = 5`: NO-GO at `cap ≤ 35`** (Stretch Phase 7b at `cap ≈ 150`) |
| **B** | `conjecture1` density **`> 1.0%`** via zero-recursion Bonferroni `Bonf_2` | **13 moduli** (`23(16tri), 25(8tri), 29(8tri), 31..59`) hit **`Bonf_2 = 1.01318% > 1/100`** (`1,047` mats, `0/130,013` failures). Even cleaner **`max-8tri` 22-modulus set** (`25..89`) hits **`1.00510%`** in only **`988` mats**! Max 25 moduli (`d ≤ 130`): **`1.21334%`**. | **STRONG GO** |
| **C** | `conjecture4` breaking `1·m²` toward `1.5·m²` / `2.0·m²` | Full 6-perm interval union covers **`[0, 2.00·m²]` with `0` gaps for ALL `m ∈ [12..160]`** (`zero_gap_m0 = 12`). Only **3** consecutive skew pairs exist across `m ∈ [12..160]` (exclusively `Q = 68, 69` at `m ∈ {35, 36, 37}`); **`0` skew layers** at `m = 120, 160`. | **CONDITIONAL GO** (immediate `m*(m+K)` extension; `2·m²` awaits clean balanced-triple lemma) |
| **D** | `conjecture3` up to `k = 100` + Mathlib4 4-PR split | **`100/100` witnesses found** (`max_n = 14,696` at `k = 100`; `k ≤ 50: 3,557`, `k ≤ 60: 4,917`, `k ≤ 75: 8,342`); `49.7×` estimated `aFast` steps vs `k ≤ 30` (`28,551 → 1,419,355`). Clean 4-PR stacked Mathlib4 split (`~471–678` lines/PR, or 5 PRs `~325–539` lines/PR). | **STRONG GO** (`k ≤ 60` or chunked `k ≤ 100`) |

### 简体中文
截至 `main` 分支提交 `78a880c80cec61578941e7c83d8083a267f709b6`，**Conjecture-A160324（`v5.0`）** 已包含 **9 个通过 Lean 4 (`v4.36.0`) 内核验证的证明模块**（精确 `8,532` 行，**`103` 条 `#print axioms` 审计定理**，`-DwarningAsError=true`，零 `sorry`，零 `native_decide`，默认 `maxHeartbeats`，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）、两份独立 Mathlib4 PR 候选文件（`SumThreeSquares_MathlibPR.lean` `1,564` 行、`CauchyPolygonal_MathlibPR.lean` `2,258` 行）、14 页双语专著、自动化 GitHub Actions CI 以及零 `._proof_*` 辅助常量的 11 定理 Palomar Registry 提交包（机械验证已通过，正等待自动化编辑审稿）。

本次第七阶段（`v6.0`）Colab 侦察冲刺在 **ITP 2027**（LIPIcs，正文 15 页不含参考文献，轻量双盲；**摘要截止：2027 年 2 月 8 日 AoE**；**全文截止：2027 年 2 月 15 日 AoE**）前定量评估了四条高价值突破方向，核心结论见上表：**Probe B（零递归 Bonferroni `> 1.0%` 正密度）** 与 **Probe D（`conjecture3` 扩展至 `k ≤ 60 / 100`）** 为**强烈 GO**；**Probe C（`conjecture4` 突破 `m²` 至 `2m²`）** 实证零缺口但需区分“有限范围验证”与“无条件解析平衡三元组引理”，列为**有条件 GO**；**Probe A** 中 `m = 4` 因 `CRT8 = 50%` 障碍及缺少各向异性三元种子定理判定为 **NO-GO**，`m = 5` 在 `cap ≤ 35` 下判定为 **NO-GO**（但已确认无同余障碍，可作为 Phase 7b 冲刺目标）。

> **Open-Problem Honesty Notice / 开放问题诚实声明：** Unrestricted OEIS A160324 Conjectures 1–5 remain open research problems. / 未受限制的 OEIS A160324 猜想 1–5 仍是开放研究问题。

---

## 2. Phase 7 Colab Reconnaissance Results (Probes A–D) / 第七阶段 Colab 侦察结果

All 5 Weyl-chamber subdivisions (`0split`, `2split`, `4tri`, `8tri`, `16tri`) passed exact lattice-point partition sanity checks (`2,023 / 2,023` points in `{s ≥ t ≥ u ≥ 0}`), and both CRT-factored bitmasks (`m = 5`: `8,640 = 24 × 12 × 30` residues mod `60`; `m = 3`: `288 = 24 × 12` residues mod `12`) matched brute-force modular enumeration identically.

### 2.1 Probe A — `conjecture5` ($r = 0$) Positive Density at $m = 5$ and $m = 4$

**$m = 5$ Exact Orthogonal Octant Sphere (`S² + T² + U² = 60n + 41`):**
For odd $d$ coprime to $60$, $d^2 \equiv 1 \pmod{60}$ ($d \equiv \pm 1 \pmod 5$) requires seed sphere `60k + 41` (`c = 41(d²-1)/60`), whereas $d^2 \equiv 49 \pmod{60}$ ($d \equiv \pm 2 \pmod 5$) requires seed sphere **`60k + 29`** (`c = (29d²-41)/60`). Both `41` and `29` lie in `{1, 5} (mod 8)`, so `LegendreThreeSquares.sum_three_squares_of_mod_eight_eq_one_or_five` seeds both unconditionally. Note that mod 5, `1` and `4` are quadratic residues, so each has `30` ternary representations (giving `24 × 12 × 30 = 8,640` valid triples mod `60`).

| Modulus $d$ | Seed $M_0$ | $c = (M_0 d^2 - 41)/60$ | Euler Mats | `0split` min% | `2split` min% | `4tri` min% | Status (`cap = 35`) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| 49 | 41 | 1,640 | 2,736 | 42.94% | 44.10% | 45.21% | Fail (`< 90%`) |
| 61 | 41 | 2,542 | 2,976 | 43.47% | 43.70% | 45.23% | Fail |
| 71 | 41 | 3,444 | 3,456 | 43.47% | 45.07% | 46.64% | Fail |
| 77 | 29 | 2,865 | 4,608 | 44.79% | 45.14% | 46.18% | Fail |
| 79 | 41 | 4,264 | 3,840 | 43.89% | 44.05% | 46.57% | Fail |
| 89 | 41 | 5,412 | 4,320 | 44.40% | 44.86% | 46.11% | Fail |
| 91 | 41 | 5,658 | 5,376 | 45.12% | 45.02% | 46.88% | Fail |
| 101 | 41 | 6,970 | 4,896 | 44.79% | 45.44% | 46.09% | Fail |
| 119 | 41 | 9,676 | 6,912 | 46.76% | 47.13% | 47.22% | Fail |
| 121 | 41 | 10,004 | 6,384 | 44.51% | 45.86% | 47.22% | Fail |
| 133 | 29 | 8,549 | 7,680 | 45.05% | 46.48% | 48.24% | Fail |
| 143 | 29 | 9,883 | 8,064 | 45.49% | 46.83% | 48.12% | Fail |
| 169 | 41 | 19,516 | 8,784 | 46.60% | 46.88% | 47.29% | Fail |

Because no modulus crossed `90%` under `4tri` with `cap = 35`, the `8tri` tweak was not triggered at `cap = 35`. **Crucial Follow-Up Unlimited-Cap Diagnostic (`0split`, `cap = 500`):**

| $d$ | $M_0$ | Cone Mats | CRT mod 4 | CRT mod 3 | CRT mod 5 | Unlimited Cov% | Mats Used |
| ---: | ---: | ---: | :---: | :---: | :---: | ---: | ---: |
| 49 | 41 | 48 | `24/24` | `12/12` | `30/30` | `50.62%` | 46 |
| 77 | 29 | 90 | `24/24` | `12/12` | `30/30` | `72.38%` | 85 |
| 91 | 41 | 93 | `24/24` | `12/12` | `30/30` | `73.80%` | 86 |
| 119 | 41 | 157 | `24/24` | `12/12` | `30/30` | **`91.20%`** | 131 |
| 143 | 29 | 150 | `24/24` | `12/12` | `30/30` | `88.87%` | 125 |

**Key Insight:** There is **zero congruence obstruction** at `m = 5` — the failure at `cap = 35` is purely a covering-number effect (`8,640` residues mod `60` is `30×` larger than `m = 3`'s `288` residues mod `12`). Larger composite moduli (`d ≥ 161` with `cap ≈ 150`) should achieve 100% coverage in a dedicated Phase 7b sprint.

**$m = 4$ Reduced Anisotropic Ellipsoid (`5u₁² + 15v₂² + 3u₃² = 120n + 47`):**
Across the 8 highest-multiplicity Clifford/Cayley scaling factors `Δ ∈ {319, 331, 361, 259, 301, 349, 379, 271}` (up to `320` primitive automorphs, `40` mapping `(1,1,1)` into the positive octant), every single `Δ` hit `CRT3 = 100.0%`, `CRT5 = 100.0%`, and an **exact `CRT8 = 50.0%` obstruction**. Combined with the lack of a Mathlib ternary anisotropic seed theorem, `m = 4` positive density via Cayley automorphs is a clear **NO-GO**.

**简体中文。** 在 `m = 5`（`S²+T²+U²=60n+41`）上，模 5 二次剩余 `1` 与 `4` 各有 `30` 个解（共 `8,640` 个模 60 同余类）。`cap = 35` 下全部 13 个模数均停在 `42.9%–48.2%`；但无上限诊断证实 **不存在任何同余障碍**（`CRT4=24/24, CRT3=12/12, CRT5=30/30`），`d = 119` 在 `0split` 下已达 **`91.20%`（131 个矩阵）**。在 `m = 4` 上，所有 8 个高重数 `Δ` 均存在 **`CRT8 = 50.0%`** 的精确障碍且缺少三元各向异性种子定理，故判定为 **NO-GO**。

---

### 2.2 Probe B — `conjecture1` Positive Density Breaking **`> 1.0%`** (Zero-Recursion Bonferroni)

Scanning all `42` odd moduli `5 ≤ d ≤ 130` coprime to `6`, **`36 / 42`** achieved 100% mod-12 coverage at `cap ≤ 25` matrices/sub-cone (including **`d = 23` via the `16tri` tweak!**). Note that `d ∈ {5, 7, 11, 13, 17, 19}` failed even at `16tri` (`17, 19`).

To guarantee 100% `lake comparator` compatibility (avoiding the well-founded recursion `._proof_*` mismatch observed on `exactUnionDensityQ` in `v5.0`), we use the **zero-recursion 2-term Bonferroni lower bound**:
$$\mathrm{Bonf}_2(L) = \sum_{d \in L} \frac{1}{d^2} - \sum_{i < j} \frac{1}{\mathrm{lcm}(d_i, d_j)^2} \le \mu\!\left(\bigcup_{d \in L} \{n : d^2 \mid 6n + 1\}\right).$$

**Option B1 — Minimal Modulus Count (`13` moduli, uses `16tri` on `d = 23`):**
`L₁₃ = [23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59]` (`1,047` total matrices, **`0` empirical failures** across `k ∈ [0, 10_000]` for all `13` moduli = `130,013` verified witnesses):
$$\mathrm{Bonf}_2(L_{13}) = \frac{72290141312904807192119691025506439}{7134970047771531913411136891581680625} \approx \mathbf{1.01318\%} > \frac{1}{100}.$$

| Step | Added $d$ | Split | Sub-cone Matrix Counts | Total Mats | Cumulative `Bonf_2` |
| ---: | ---: | :---: | :--- | ---: | ---: |
| 1 | 23 | `16tri` | `[19,16,18,16,18,21,16,21,19,16,16,16,18,16,22,20]` | 288 | `0.18904%` |
| 2 | 25 | `8tri` | `[19,19,20,22,18,17,17,16]` | 148 | `0.34873%` |
| 3 | 29 | `8tri` | `[23,19,16,16,18,19,19,17]` | 147 | `0.46722%` |
| 4 | 31 | `2split` | `[23,23]` *(already proved in `v4.0`)* | 46 | `0.57080%` |
| 5 | 35 | `2split` | `[19,17]` *(already proved in `v3.1`)* | 36 | `0.64883%` |
| 6 | 37 | `4tri` | `[19,21,21,16]` | 77 | `0.72140%` |
| 7 | 41 | `4tri` | `[19,18,16,20]` | 73 | `0.78045%` |
| 8 | 43 | `2split` | `[23,20]` *(already proved in `v4.0`)* | 43 | `0.83411%` |
| 9 | 47 | `2split` | `[21,22]` | 43 | `0.87900%` |
| 10 | 49 | `0split` | `[22]` *(already proved in `v3.1`)* | 22 | `0.91865%` |
| 11 | 53 | `2split` | `[19,17]` *(already proved in `v4.0`)* | 36 | `0.95392%` |
| 12 | 55 | `0split` | `[22]` *(already proved in `v4.0`)* | 22 | `0.98474%` |
| 13 | 59 | `4tri` | `[18,16,16,16]` | 66 | **`1.01318%`** |

**Option B2 — Cleaner Matrix Budget (`22` moduli, NO `16tri` required!):**
`L₂₂ = [25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 89]` (max `8tri`, tiny `0split` covers for `65..89`):
- **`Bonf_2(L₂₂) = 1.00510% > 1/100`**, **`988` total matrices** (`59` fewer matrices than `L₁₃`, and no `16tri` cone code needed!).
- For comparison, restricting to `0split/2split/4tri` only (max 25 moduli) tops out at **`0.78521%`** (`793` mats), while the full **25-modulus set** (`d ≤ 130` with `16tri` on `23`) reaches **`Bonf_2 = 1.21334%`** (`∑ 1/d² = 1.23255%`, `1,317` mats).

**简体中文。** 扫描 `5 ≤ d ≤ 130` 全部 `42` 个与 `6` 互素的奇模数，共 **`36`** 个在 `cap ≤ 25` 下实现 100% 模 12 全覆盖（其中 **`d = 23` 依靠 `16tri` 微调成功突破**！）。采用完全无良基递归、天然兼容 `lake comparator` 的二阶 Bonferroni 下界 `Bonf_2`：仅 **13 个模数 `L₁₃`**（`1,047` 个矩阵，6 个已证 + 7 个新增，**`130,013` 次实证检查零失败**）即达 **`1.01318% > 1/100`**；若免去 `16tri`，**22 模数 `L₂₂`**（最高 `8tri`）仅需 **`988` 个矩阵**即可达 **`1.00510%`**；25 模数上限达 **`1.21334%`**。

---

### 2.3 Probe C — `conjecture4` Breaking `1·m²` Toward `1.5·m²` / `2.0·m²`

Across all `m ∈ [12, 160]` and `Q ≤ 2m`:

| Mechanism | Total Skew Layers (`Q ≤ 2m`) | Consecutive Skew Pairs | Max Run Length | Sample Skew `Q` at `m = 120, 160` |
| :--- | ---: | ---: | ---: | :---: |
| `id_only` (canonical 6-perm) | 54 | **3** | **2** | **`[]` (0 layers!)** |
| `R₃` | 54 | 3 | 2 | `[]` |
| `R₃ + R₅` | 54 | 3 | 2 | `[]` |
| `R₃ + R₅ + R₇` | 54 | 3 | 2 | `[]` |

- **Exact location of all 3 consecutive skew pairs in `m ∈ [12..160]`:** EXCLUSIVELY `(m, [Q, Q+1]) = (35, [68, 69]), (36, [68, 69]), (37, [68, 69])`. For every `m ∈ [38, 160]`, there are **zero** consecutive skew pairs in `Q ≤ 2m`.
- **Full 6-perm interval union coverage (`[0, ⌊c·m²⌋]`):** **`zero_gap_m0 = 12, fails = 0`** across **all** `m ∈ [12..160]` for **every** tested constant **`c ∈ {1.25, 1.50, 1.75, 2.00}`**!
- **Mathematical Honesty Gap (`Q % 3 ≠ 2` min-spread check):** Skipping *every* `Q ≡ 2 (mod 3)` layer leaves small-`Q` gaps (`149/149` failing `m` at `Q = 5`), and the worst min-spread ratio observed in `Q ≤ 324` is `spread / √Q = 9.3386` (at `Q = 258`, triple `[19, 12, 7]`, `spread = 150`). Therefore, an **unconditional** Lean theorem `∀ m ≥ m₀, ∀ n ≤ 2m², Conjecture4At m n` requires a clean **constructive balanced-triple existence theorem** (showing every sufficiently large `Q`, or at least one of `{Q-1, Q, Q+1}`, admits a ternary triangular decomposition with spread `≤ 2(m - 2)` — e.g., via Gauss's ternary class-number / Ankeny-style argument on `8Q + 3` or bounding `|x - y|` near `√(Q/3)` using two-square/three-square shifts).

**简体中文。** 在 `m ∈ [12, 160]` 范围内，全部 6 排列区间并对 **`c = 1.25, 1.50, 1.75, 2.00`** 均实现 **`zero_gap_m0 = 12`、零缺口全覆盖**；`Q ≤ 2m` 中仅有的 3 对连续偏斜层全部局限在 `m ∈ {35, 36, 37}` 的 `Q = 68, 69`，而 `m = 120, 160` 甚至出现 **0 个偏斜层**！但需诚实指出：要将其升级为对**所有** `m ≥ m₀` 的无条件 Lean 定理 `∀ m ≥ m₀, n ≤ 2m²`，仍需补上一条构造性“低展宽三三角数分解”引理。

---

### 2.4 Probe D — `conjecture3` Minimal Witnesses (`k ∈ [1..100]`)

All **`100 / 100`** minimal witnesses `n` with `a(n) = k` were found below `n = 200,000`:

| Threshold | `max_n` | Witness `(k, max_n)` | Est. `aFast` Kernel Steps | Multiplier vs `k ≤ 30` |
| :--- | ---: | :---: | ---: | ---: |
| `k ≤ 30` *(in `v5.0`)* | `1,046` | `(30, 1046)` | `28,551` | `1.0×` |
| `k ≤ 40` | `2,336` | `(39, 2336)` | — | — |
| `k ≤ 50` | `3,557` | `(50, 3557)` | — | — |
| `k ≤ 60` | `4,917` | `(54/60)`* | — | — |
| `k ≤ 75` | `8,342` | — | — | — |
| **`k ≤ 100`** | **`14,696`** | **`(100, 14696)`** | **`1,419,355`** | **`49.7×`** |

*\*Full exact witness array `[1..100]` is archived in `certificates/colab_phase7_recon.json` under `probe_d_conjecture3_and_mathlib_split.witnesses_k1_100`.*

**简体中文。** 在 `n ≤ 200,000` 内找齐全部 **`100 / 100`** 个 `a(n) = k` 最小见证（`max_n = 14,696`）；`aFast` 二分搜索步数相比 `k ≤ 30` 增长约 **`49.7×`**，用 10–12 个分块 `decide` 引理即可在默认 `maxHeartbeats` 下轻松证毕 `conjecture3_le_60` 乃至 `conjecture3_le_100`。

---

## 3. GO / NO-GO Decisions & Phase 7 (`v6.0`) Scope / 第七阶段范围与决策

Keep all **9 verified `v5.0` proof modules** (`8,532` lines) **100% byte-immutable** (`git diff main -- proofs/...` empty) and place new Phase 7 proofs in one or two new modules:

1. **`proofs/OeisA160324_OnePercentDensity.lean` — STRONG GO (Headline `v6.0` Result):**
   - Implement the generic `4tri` / `8tri` (and optionally `16tri`) linear Weyl-cone dispatchers (`omega`-trivial integer dot-product classifiers).
   - **Recommended pick:** **Option B2 (`L₂₂`, 22 moduli, `max 8tri`, `988` total matrices, `Bonf_2 = 1.00510%`)** for lower heartbeat load and simpler `8tri` code — OR **Option B1 (`L₁₃`, 13 moduli, `16tri` on `d = 23`, `1,047` mats, `Bonf_2 = 1.01318%`)** for fewer theorems & tighter `Challenge.lean` list. Reuse the 6 already-proved `v3.1`/`v4.0` moduli (`31, 35, 43, 49, 53, 55`) directly!
   - Prove **`conjecture1_of_dvd_union_one_percent`** and **`conjecture1_bonf2_gt_one_percent`** using **zero-recursion `bonf2Q`** (`List.sum` over explicit pairs — zero `termination_by`, zero `._proof_*`, 100% `lake comparator`-safe!).
   - Corollary **`conjecture5_m3_bonf2_gt_one_percent`** directly lifts `> 1.0%` positive density to `Conjecture5At 3`.
2. **`conjecture3_le_100` (inside `proofs/OeisA160324_OnePercentDensity.lean` or `proofs/OeisA160324_Phase7.lean`) — STRONG GO:**
   - Reuse `aFast` & `a_eq_aFast` from `OeisA160324_EllipsoidAndC3.lean` across 10–12 compact chunked `decide` theorems (`c3_check_31_40`, ..., `c3_check_91_100`, staying well under default `maxHeartbeats`), proving **`conjecture3_le_100`** (`∀ k, 1 ≤ k ≤ 100 → ∃ n, a n = k`) — a **3.3×** jump over `v5.0`'s `k ≤ 30`.
3. **`conjecture4` (`m*(m+K)` extension) — CONDITIONAL GO:**
   - Immediate low-risk win: extend `conjecture4_beyond_quadratic_v4` (`n ≤ m*(m+3)`) to **`m*(m+4)` / `m*(m+5)`** if clean finite hole closures exist via `R₃` + neighbor bridge.
   - Defer claiming unconditional `∀ m ≥ m₀, n ≤ 2m²` until an analytic balanced-triple theorem is proved without heuristic gaps.
4. **`conjecture5` at `m = 5` & `m = 4` — DEFER / NO-GO for Core `v6.0`:**
   - **`m = 4`:** **NO-GO** (`CRT8 = 50%` exact obstruction + missing anisotropic seed theorem).
   - **`m = 5`:** **NO-GO at `cap ≤ 35`**; optional **Phase 7b stretch** probing `d ∈ {161, 187, 209, 221}` with chunked `cap ≈ 150` kernel `decide` only *after* `Bonf_2 > 1.0%`, `conjecture3_le_100`, and the ITP 2027 draft are locked.

---

## 4. Mathlib4 Stacked-PR Upstreaming Plan / Mathlib4 分层 PR 计划

Mapped directly from the audited line ranges of `artifacts/SumThreeSquares_MathlibPR.lean` (`1,564` lines) and `artifacts/CauchyPolygonal_MathlibPR.lean` (`2,258` lines):

| PR | Target Mathlib4 Path | Source Artifact & Lines | Size | Headline Exports |
| :---: | :--- | :--- | ---: | :--- |
| **PR 1** | `Mathlib/NumberTheory/SumThreeSquares/UnimodularReduction.lean` | `SumThreeSquares_MathlibPR.lean:51-521` | `~471L` | `unimodular_two_exists_orthonormal`, `unimodular_three_exists_unit`, `unimodular_three_represents_sq` |
| **PR 2** | `Mathlib/NumberTheory/SumThreeSquares/Eureka.lean` | `SumThreeSquares_MathlibPR.lean:522-1025` | `~504L` | `sum_three_squares_of_mod_eight_eq_three_squarefree`, `sum_three_squares_of_mod_eight_eq_three`, `gauss_eureka` |
| **PR 3** | `Mathlib/NumberTheory/SumThreeSquares/Legendre.lean` | `SumThreeSquares_MathlibPR.lean:1026-1564` | `~539L` | `sum_three_squares_of_two_mul_odd`, `sum_three_squares_of_mod_eight_eq_one_or_five`, `not_sum_three_squares_of_four_pow_mul_eight_add_seven`, `legendre_sum_three_squares_iff` |
| **PR 4a** | `Mathlib/NumberTheory/PolygonalNumber/CauchyBasic.lean` | `CauchyPolygonal_MathlibPR.lean:1581-1905` | `~325L` | `cauchy_triangular`, `cauchy_square`, `nathanson_cauchy_lemma`, `cauchy_strong_large` |
| **PR 4b** | `Mathlib/NumberTheory/PolygonalNumber/Cauchy.lean` | `CauchyPolygonal_MathlibPR.lean:1906-2258` | `~353L` | `cauchy_strong_small`, `cauchy_polygonal_strong`, `cauchy_polygonal_number_theorem` |

**Compliance Note:** Open a brief human-written RFC thread in Lean Zulip `#mathlib4` first, tag every PR honestly with `LLM-generated` disclosing Google Antigravity + Lean 4 + Colab assistance, and write all reviewer/Zulip replies manually per Mathlib4 policy.

---

## 5. ITP 2027 (Feb 8 Abstract / Feb 15 Paper) + arXiv 7-Week Roadmap / 七周投稿路线图

### 5.1 LIPIcs 15-Page Section Budget (Excl. References)

| Section | Title | Target Pages |
| :---: | :--- | ---: |
| 1 | Introduction, Contributions & Open-Problem Scope Declaration | 1.5 |
| 2 | From-Scratch Legendre Three-Square Theorem & Gauss's Eureka (Ankeny 1957) | 2.5 |
| 3 | Full Fermat–Cauchy Polygonal Number Theorem (Nathanson 1987 + 291-Node Kernel Chain) | 2.0 |
| 4 | Additive Covering Machinery for `conjecture4` & `conjecture2` Quasi-Exponential Tower | 3.0 |
| 5 | Positive Density (`> 1.0%`) for `conjecture1`/`5` via Weyl Cones & Zero-Recursion Bonferroni | 2.5 |
| 6 | `conjecture3` (`aFast`, `k ≤ 100`), Clifford/Cayley Engine (`m ≥ 4`), & `m = 5` Bijection | 1.5 |
| 7 | Verification Engineering, Palomar Registry Compatibility & Related Work | 1.5 |
| 8 | Limitations, Open Problems & Conclusion | 0.5 |
| — | **Total (excl. references)** | **15.0 pp** |

### 5.2 7-Week Calendar (Dec 28, 2026 – Feb 15, 2027)

- **Week 1 (Dec 28 – Jan 3):** Implement Phase 7 (`v6.0`) Lean module (`Bonf_2 > 1.0%` + `conjecture3_le_100` + optional `m*(m+4)`); pass `verify_lean.ps1`, transitive comparator (`0` mismatches), and `pytest`. Post human-written `#mathlib4` Zulip RFC for PR #1–#4.
- **Week 2 (Jan 4 – Jan 10):** Optional Phase 7b stretch probe (`m = 5` `d ≥ 161` if ROI warrants); freeze `v6.0` codebase & generate updated `v6.0` bilingual archival monograph + anonymized Zenodo/artifact snapshot.
- **Week 3 (Jan 11 – Jan 17):** Draft LIPIcs ITP 2027 paper Sections 1–4 (migrating theorem statements verbatim from Lean 4 signatures).
- **Week 4 (Jan 18 – Jan 24):** Draft Sections 5–8, tables, axiom audit summary, and exact benchmark figures; prepare anonymous review repository.
- **Week 5 (Jan 25 – Jan 31):** Complete lightweight double-blind scrub + full proof-vs-prose fidelity audit + co-check every quantitative claim against `certificates/*.json` and `#print axioms`.
- **Week 6 (Feb 1 – Feb 8):** Polish, run LaTeX/LIPIcs page-limit check (`≤ 15` pp excl. refs, zero overfulls), **submit ITP 2027 Abstract (Feb 8, 2027 AoE)**.
- **Week 7 (Feb 9 – Feb 15):** Final camera-ready-quality proofreading + anonymous artifact smoke test, **submit ITP 2027 Full Paper (Feb 15, 2027 AoE)**, and prepare de-anonymized **arXiv `math.NT` / `cs.LO`** preprint (release aligned with conference policy).

### 5.3 Lightweight Double-Blind & Anonymized Artifact Checklist
- [ ] Remove author names, GitHub username, repo URLs, and self-identifying acknowledgements from the submitted PDF (`author{Anonymous Author(s)}`).
- [ ] Refer to companion repository and Palomar registration neutrally in the third person (or anonymized link/Zenodo anonymous preview bundle).
- [ ] Scrub PDF metadata (`\pdfinfo` / `Author`), file comments, and anonymized Lean artifact tarball of local paths, usernames, and email headers.
- [ ] Verify the anonymized Lean artifact builds cleanly offline/via Mathlib cache (`lake build` + `verify_lean.ps1` + `#print axioms`).

### 5.4 Post-Feb-15 C2 Erdős Target Scouting Note / 二月十五日后 C2 靶标备忘
After the Feb 15 ITP 2027 submission, scout the next standalone additive-combinatorics / number-theory formalization target (e.g., open `formal-conjectures` Erdős problems with clean elementary/analytic handles). **Explicit Exclusion Note:** **Erdős #881** was **resolved in December 2026** (order-17 resolution) and must **not** be re-targeted as an open problem; prioritize genuinely open problems confirmed against live `google-deepmind/formal-conjectures` and `erdosproblems.com` status before launching any Colab recon.
