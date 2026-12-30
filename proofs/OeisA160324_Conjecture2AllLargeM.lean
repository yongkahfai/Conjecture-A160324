module

public import CauchyPolygonal
public import OeisA160324_MultiLayer
public import OeisA160324_Conjecture2M5Complete

/-!
# OEIS A160324 Phase 9A — Complete Resolution of Sun's Conjecture 2 for All `m ≥ 8`

Proves unconditionally (zero `sorry`, zero `native_decide`, zero `set_option`,
zero `termination_by`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- `conjecture2_large_ge_13`: `∀ m n, 13 ≤ m → 650 * (3 * m - 3) ≤ n → Conjecture2At m n`
  via symmetric outside-in pairing (`p_{m+1+i}(x) + p_{2m-i}(x) = (3m-3) T(x) + 2x`),
  two `{0, 2}` jump summands, `m - 10` `{0, 1}` slack summands, wraparound-free `B`-shift,
  and `CauchyPolygonal.nathanson_cauchy_lemma`.
- `conjecture2_all_m_ge_20`: closes all `m ≥ 20, n : ℕ` using `conjecture2_quintic` (`m ≥ 40`)
  and `conjecture4_slack2_interval` + two `conjecture2_buffer_extend` steps (`20 ≤ m < 40`).
- `conjecture2_all_m_ge_8`: closes `m ∈ {8..19}` via compact kernel-checked residue tables
  and tiny `[2m, U₀]` prefix bases + `conjecture2_buffer_extend`, proving Sun's Conjecture 2
  for **every `m ≥ 8` and every `n : ℕ`**.
- `conjecture2_m5_and_all_ge_8`: combined with `conjecture2_m5_all_nat`, reduces Sun's
  entire open Conjecture 2 (`∀ m > 2, ∀ n : ℕ`) to just four finite orders `m ∈ {3, 4, 6, 7}`.
-/

@[expose] public section

namespace OeisA160324

/-! ### Part 0: Local Window-Free Helpers -/

private lemma winFree_to_c2 {m a b n : ℕ} (h : Conjecture2WindowFree m a b n) :
    Conjecture2At m n := by
  obtain ⟨x, _, hx⟩ := h
  exact ⟨x, hx⟩

private lemma winFree_of_slack (m t n : ℕ) (hmt : 3 + t ≤ m) (h : Conjecture4SlackAt m t n) :
    Conjecture2WindowFree m 3 (3 + t) n := by
  obtain ⟨x1, x2, x3, r, hr, hn⟩ := h
  let g : ℕ → ℕ := fun k =>
    if k = 0 then x1
    else if k = 1 then x2
    else if k = 2 then x3
    else if k < 3 + t then 0
    else if k < 3 + t + r then 1
    else 0
  refine ⟨fun i => g i.val, ?_, ?_⟩
  · intro i hi_lo hi_hi
    simp [g, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega, hi_hi]
  · let f : ℕ → ℕ := fun k => polygonalNumber (m + k + 1) (g k)
    have hsum : (∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (g i.val)) =
        ∑ k ∈ Finset.range m, f k := Fin.sum_univ_eq_sum_range f m
    rw [hsum]
    have hm_split : m = (3 + t) + r + (m - (3 + t) - r) := by omega
    conv_rhs => rw [hm_split, Finset.sum_range_add, Finset.sum_range_add]
    have hhead : ∑ k ∈ Finset.range (3 + t), f k =
        polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 := by
      rw [Finset.sum_range_add]
      have h012 : ∑ k ∈ Finset.range 3, f k =
          polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 := by
        simp [Finset.sum_range_succ, f, g]
      have hzero : ∑ k ∈ Finset.range t, f (3 + k) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk_lt : k < t := Finset.mem_range.mp hk
          simp [f, g, show 3 + k ≠ 1 by omega, show 3 + k ≠ 2 by omega, show 3 + k < 3 + t by omega]
      rw [h012, hzero, add_zero]
    have hones : ∑ k ∈ Finset.range r, f (3 + t + k) = r := by
      calc ∑ k ∈ Finset.range r, f (3 + t + k)
          = ∑ _k ∈ Finset.range r, 1 := Finset.sum_congr rfl fun k hk => by
              have hk_lt : k < r := Finset.mem_range.mp hk
              simp [f, g, show 3 + t + k ≠ 1 by omega, show 3 + t + k ≠ 2 by omega,
                show ¬ (3 + t + k < 3 + t) by omega, show 3 + t + k < 3 + t + r by omega]
        _ = r := by simp
    have htail : ∑ k ∈ Finset.range (m - (3 + t) - r), f (3 + t + r + k) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp [f, g, show 3 + t + r + k ≠ 1 by omega, show 3 + t + r + k ≠ 2 by omega,
          show ¬ (3 + t + r + k < 3 + t) by omega, show ¬ (3 + t + r + k < 3 + t + r) by omega]
    rw [hhead, hones, htail, add_zero]
    exact hn

/-! ### Part 1: Symmetric Outside-In Pairing Identity -/

/-- Exact index-cancelling pairing identity for `p_{m+1+i}` and `p_{2m-i}`:
`p_{m+1+i}(x) + p_{2m-i}(x) = (3m - 3) * T(x) + 2 * x`. -/
lemma symmetric_pairing_pair (m i x : ℕ) (h1 : 1 ≤ m) (hi : i < m) :
    polygonalNumber (m + i + 1) x + polygonalNumber (m + (m - 1 - i) + 1) x =
      (3 * m - 3) * tri x + 2 * x := by
  simp only [polygonalNumber_eq_tri]
  have hL : m + i + 1 - 2 = m - 1 + i := by omega
  have hR : m + (m - 1 - i) + 1 - 2 = 2 * m - 2 - i := by omega
  have hcoef : (m - 1 + i) + (2 * m - 2 - i) = 3 * m - 3 := by omega
  rw [hL, hR]
  calc
    ((m - 1 + i) * tri x + x) + ((2 * m - 2 - i) * tri x + x)
        = ((m - 1 + i) + (2 * m - 2 - i)) * tri x + 2 * x := by ring
    _ = (3 * m - 3) * tri x + 2 * x := by rw [hcoef]

/-- Helper turning a paired Nathanson decomposition + inner assignment `mid : ℕ → ℕ`
(evaluated on `i ∈ [4, m - 5]`) into `Conjecture2At m n`. -/
private lemma conjecture2At_of_paired_nathanson (m n x1 x2 x3 x4 : ℕ) (mid : ℕ → ℕ)
    (hm : 8 ≤ m)
    (hn : n = (3 * m - 3) * (tri x1 + tri x2 + tri x3 + tri x4) +
              2 * (x1 + x2 + x3 + x4) +
              ∑ k ∈ Finset.range (m - 8), polygonalNumber (m + (4 + k) + 1) (mid k)) :
    Conjecture2At m n := by
  let g : Fin m → ℕ := fun i =>
    if i.val = 0 then x1
    else if i.val = 1 then x2
    else if i.val = 2 then x3
    else if i.val = 3 then x4
    else if i.val = m - 1 then x1
    else if i.val = m - 2 then x2
    else if i.val = m - 3 then x3
    else if i.val = m - 4 then x4
    else mid (i.val - 4)
  refine ⟨g, ?_⟩
  let f : ℕ → ℕ := fun i =>
    polygonalNumber (m + i + 1)
      (if i = 0 then x1
       else if i = 1 then x2
       else if i = 2 then x3
       else if i = 3 then x4
       else if i = m - 1 then x1
       else if i = m - 2 then x2
       else if i = m - 3 then x3
       else if i = m - 4 then x4
       else mid (i - 4))
  have hsum : (∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (g i)) =
      ∑ i ∈ Finset.range m, f i := Fin.sum_univ_eq_sum_range f m
  rw [hsum]
  have hsplit : m = 4 + (m - 8) + 4 := by omega
  conv_rhs => rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  have hhead : ∑ i ∈ Finset.range 4, f i =
      polygonalNumber (m + 0 + 1) x1 + polygonalNumber (m + 1 + 1) x2 +
      polygonalNumber (m + 2 + 1) x3 + polygonalNumber (m + 3 + 1) x4 := by
    simp [Finset.sum_range_succ, f]
  have hmid : ∑ k ∈ Finset.range (m - 8), f (4 + k) =
      ∑ k ∈ Finset.range (m - 8), polygonalNumber (m + (4 + k) + 1) (mid k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < m - 8 := Finset.mem_range.mp hk
    simp only [f, show 4 + k ≠ 0 by omega, show 4 + k ≠ 1 by omega,
      show 4 + k ≠ 2 by omega, show 4 + k ≠ 3 by omega,
      show 4 + k ≠ m - 1 by omega, show 4 + k ≠ m - 2 by omega,
      show 4 + k ≠ m - 3 by omega, show 4 + k ≠ m - 4 by omega,
      ↓reduceIte, show 4 + k - 4 = k by omega]
  have htail : ∑ k ∈ Finset.range 4, f (4 + (m - 8) + k) =
      polygonalNumber (m + (m - 4) + 1) x4 + polygonalNumber (m + (m - 3) + 1) x3 +
      polygonalNumber (m + (m - 2) + 1) x2 + polygonalNumber (m + (m - 1) + 1) x1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have e0 : 4 + (m - 8) + 0 = m - 4 := by omega
    have e1 : 4 + (m - 8) + 1 = m - 3 := by omega
    have e2 : 4 + (m - 8) + 2 = m - 2 := by omega
    have e3 : 4 + (m - 8) + 3 = m - 1 := by omega
    rw [e0, e1, e2, e3]
    have s0 : f (m - 4) = polygonalNumber (m + (m - 4) + 1) x4 := by
      simp [f, show m - 4 ≠ 0 by omega, show m - 4 ≠ 1 by omega, show m - 4 ≠ 2 by omega,
        show m - 4 ≠ 3 by omega, show m - 4 ≠ m - 1 by omega, show m - 4 ≠ m - 2 by omega,
        show m - 4 ≠ m - 3 by omega]
    have s1 : f (m - 3) = polygonalNumber (m + (m - 3) + 1) x3 := by
      simp [f, show m - 3 ≠ 0 by omega, show m - 3 ≠ 1 by omega, show m - 3 ≠ 2 by omega,
        show m - 3 ≠ 3 by omega, show m - 3 ≠ m - 1 by omega, show m - 3 ≠ m - 2 by omega]
    have s2 : f (m - 2) = polygonalNumber (m + (m - 2) + 1) x2 := by
      simp [f, show m - 2 ≠ 0 by omega, show m - 2 ≠ 1 by omega, show m - 2 ≠ 2 by omega,
        show m - 2 ≠ 3 by omega, show m - 2 ≠ m - 1 by omega]
    have s3 : f (m - 1) = polygonalNumber (m + (m - 1) + 1) x1 := by
      simp [f, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega, show m - 1 ≠ 2 by omega,
        show m - 1 ≠ 3 by omega]
    rw [s0, s1, s2, s3]
  have hp0 := symmetric_pairing_pair m 0 x1 (by omega) (by omega)
  have hp1 := symmetric_pairing_pair m 1 x2 (by omega) (by omega)
  have hp2 := symmetric_pairing_pair m 2 x3 (by omega) (by omega)
  have hp3 := symmetric_pairing_pair m 3 x4 (by omega) (by omega)
  simp only [Nat.sub_zero] at hp0
  rw [show m - 1 - 1 = m - 2 by omega] at hp1
  rw [show m - 1 - 2 = m - 3 by omega] at hp2
  rw [show m - 1 - 3 = m - 4 by omega] at hp3
  rw [hhead, hmid, htail]
  have hpair :
      (polygonalNumber (m + 0 + 1) x1 + polygonalNumber (m + 1 + 1) x2 +
       polygonalNumber (m + 2 + 1) x3 + polygonalNumber (m + 3 + 1) x4) +
      (polygonalNumber (m + (m - 4) + 1) x4 + polygonalNumber (m + (m - 3) + 1) x3 +
       polygonalNumber (m + (m - 2) + 1) x2 + polygonalNumber (m + (m - 1) + 1) x1) =
      (3 * m - 3) * (tri x1 + tri x2 + tri x3 + tri x4) + 2 * (x1 + x2 + x3 + x4) := by
    calc
      _ = (polygonalNumber (m + 0 + 1) x1 + polygonalNumber (m + (m - 1) + 1) x1) +
          (polygonalNumber (m + 1 + 1) x2 + polygonalNumber (m + (m - 2) + 1) x2) +
          (polygonalNumber (m + 2 + 1) x3 + polygonalNumber (m + (m - 3) + 1) x3) +
          (polygonalNumber (m + 3 + 1) x4 + polygonalNumber (m + (m - 4) + 1) x4) := by ring
      _ = ((3 * m - 3) * tri x1 + 2 * x1) + ((3 * m - 3) * tri x2 + 2 * x2) +
          ((3 * m - 3) * tri x3 + 2 * x3) + ((3 * m - 3) * tri x4 + 2 * x4) := by
            rw [hp0, hp1, hp2, hp3]
      _ = _ := by ring
  omega

/-- Realizes `(if b4 then m + 5 else 0) + (if b5 then m + 6 else 0) + r` on the inner
summands `{4, ..., m - 5}` for `m ≥ 10` and `r ≤ m - 10`. -/
private lemma conjecture2At_of_paired_jumps (m n x1 x2 x3 x4 r : ℕ) (b4 b5 : Bool)
    (hm : 10 ≤ m) (hr : r ≤ m - 10)
    (hn : n = (3 * m - 3) * (tri x1 + tri x2 + tri x3 + tri x4) +
              2 * (x1 + x2 + x3 + x4) +
              (if b4 then m + 5 else 0) + (if b5 then m + 6 else 0) + r) :
    Conjecture2At m n := by
  let mid : ℕ → ℕ := fun k =>
    if k = 0 then (if b4 then 2 else 0)
    else if k = 1 then (if b5 then 2 else 0)
    else if k - 2 < r then 1
    else 0
  refine conjecture2At_of_paired_nathanson m n x1 x2 x3 x4 mid (by omega) ?_
  have hmid_eq :
      ∑ k ∈ Finset.range (m - 8), polygonalNumber (m + (4 + k) + 1) (mid k) =
        (if b4 then m + 5 else 0) + (if b5 then m + 6 else 0) + r := by
    have hsplit : m - 8 = 2 + (r + (m - 10 - r)) := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
    have h01 : ∑ k ∈ Finset.range 2, polygonalNumber (m + (4 + k) + 1) (mid k) =
        (if b4 then m + 5 else 0) + (if b5 then m + 6 else 0) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have s0 : polygonalNumber (m + (4 + 0) + 1) (mid 0) = if b4 then m + 5 else 0 := by
        cases b4 <;> simp [mid, polygonalNumber_two, show 2 ≤ m + 5 by omega]
      have s1 : polygonalNumber (m + (4 + 1) + 1) (mid 1) = if b5 then m + 6 else 0 := by
        cases b5 <;> simp [mid, polygonalNumber_two, show 2 ≤ m + 6 by omega]
      rw [s0, s1]
    have hones : ∑ k ∈ Finset.range r, polygonalNumber (m + (4 + (2 + k)) + 1) (mid (2 + k)) = r := by
      calc ∑ k ∈ Finset.range r, polygonalNumber (m + (4 + (2 + k)) + 1) (mid (2 + k))
          = ∑ _k ∈ Finset.range r, 1 := Finset.sum_congr rfl fun k hk => by
              have hklt : k < r := Finset.mem_range.mp hk
              simp [mid, show 2 + k ≠ 1 by omega, hklt]
        _ = r := by simp
    have hzeros : ∑ k ∈ Finset.range (m - 10 - r),
        polygonalNumber (m + (4 + (2 + (r + k))) + 1) (mid (2 + (r + k))) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp [mid, show 2 + (r + k) ≠ 1 by omega, show ¬(r + k < r) by omega]
    rw [h01, hones, hzeros, add_zero]
  rw [hmid_eq]; omega

/-! ### Part 2: Uniform Linear-Threshold Theorem (`∀ m ≥ 13, n ≥ 650 * (3m - 3)`) -/

/-- **Uniform Paired Nathanson Theorem**: for every `m ≥ 13` and every
`n ≥ 650 * (3 * m - 3)`, `Conjecture2At m n` holds unconditionally. -/
theorem conjecture2_large_ge_13 (m n : ℕ) (hm : 13 ≤ m) (hn : 650 * (3 * m - 3) ≤ n) :
    Conjecture2At m n := by
  let M : ℕ := 3 * m - 3
  have hM_ge : 36 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  let q : ℕ := n / M
  have hq_ge : 650 ≤ q :=
    (Nat.le_div_iff_mul_le hM_pos).mpr hn
  let s : ℕ := Nat.sqrt (6 * q)
  have hs_lo : s * s ≤ 6 * q := Nat.sqrt_le (6 * q)
  have hs_hi : 6 * q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (6 * q)
  have hs_ge : 62 ≤ s := by
    by_contra hlt; push Not at hlt
    have : (s + 1) * (s + 1) ≤ 62 * 62 := Nat.mul_le_mul (by omega) (by omega)
    omega
  let B1 : ℕ := if (s + 2) % 2 = 1 then s + 2 else s + 3
  have hB1_odd : B1 % 2 = 1 := by dsimp only [B1]; split_ifs <;> omega
  have hB1_lo : s + 2 ≤ B1 := by dsimp only [B1]; split_ifs <;> omega
  have hB1_hi : B1 ≤ s + 3 := by dsimp only [B1]; split_ifs <;> omega
  have hMq_le_n : M * q ≤ n := Nat.mul_div_le n M
  have h2B1_le_n : 2 * B1 ≤ n := by
    have h2 : 2 * B1 ≤ 2 * (s + 3) := by omega
    have h3 : 2 * (s + 3) ≤ q := by nlinarith only [hs_lo, hs_ge]
    nlinarith only [hM_ge, hMq_le_n, h2, h3]
  let a : ℕ := (n - 2 * B1) / M
  let u : ℕ := (n - 2 * B1) % M
  have hdiv : M * a + u = n - 2 * B1 := Nat.div_add_mod (n - 2 * B1) M
  have hu_lt : u < M := Nat.mod_lt _ hM_pos
  have ha_le_q : a ≤ q := Nat.div_le_div_right (Nat.sub_le n (2 * B1))
  have hex : ∃ (j r : ℕ) (b4 b5 : Bool),
      j ≤ 4 ∧ r ≤ m - 10 ∧
      4 * j + ((if b4 then m + 5 else 0) + (if b5 then m + 6 else 0) + r) = u := by
    by_cases c1 : u ≤ m - 10
    · exact ⟨0, u, false, false, by omega, c1, by simp⟩
    · by_cases c2 : u ≤ m + 4
      · let j := (u - (m - 10) + 3) / 4
        exact ⟨j, u - 4 * j, false, false, by omega, by omega, by simp; omega⟩
      · by_cases c3 : u ≤ 2 * m - 5
        · exact ⟨0, u - (m + 5), true, false, by omega, by omega, by simp; omega⟩
        · by_cases c4 : u ≤ 2 * m + 10
          · let j := (u - (2 * m - 5) + 3) / 4
            exact ⟨j, u - 4 * j - (m + 5), true, false, by omega, by omega, by simp; omega⟩
          · exact ⟨0, u - (2 * m + 11), true, true, by omega, by omega, by simp; omega⟩
  obtain ⟨j, r, b4, b5, hj_le, hr_le, hju⟩ := hex
  let B : ℕ := B1 + 2 * j
  have hB_odd : B % 2 = 1 := by omega
  have hB_lo : s + 2 ≤ B := by omega
  have hB_hi : B ≤ s + 11 := by omega
  have h6a_lt : 6 * a < B ^ 2 - B + 4 := by
    have h1 : (s + 1) * (s + 1) ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B - 1) * (B - 1) ≤ B ^ 2 - B + 4 := by
      have hsq : (B : ℤ) ^ 2 = ((B : ℤ) - 1) ^ 2 + 2 * ((B : ℤ) - 1) + 1 := by ring
      have hle : B ≤ B ^ 2 := by rw [sq]; exact Nat.le_mul_self B
      zify [hle, show 1 ≤ B by omega]; nlinarith only [hsq]
    omega
  have hlo : B ^ 2 < 8 * a + 4 * B := by
    have hMa_exact : M * q ≤ M * a + 2 * B1 + M := by
      have h1 : M * a + u + 2 * B1 = n := by omega
      omega
    have h1 : 3 * (M * (B ^ 2 - 4 * B) + 16 * B1 + 8 * M) < 4 * M * s ^ 2 := by
      have hMz : (36 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_ge
      have hsz : (62 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_ge
      have hBhiz : (B : ℤ) ≤ (s : ℤ) + 11 := by exact_mod_cast hB_hi
      have hBloz : (s : ℤ) + 2 ≤ (B : ℤ) := by exact_mod_cast hB_lo
      have hB1z : (B1 : ℤ) ≤ (s : ℤ) + 3 := by exact_mod_cast hB1_hi
      have hB2_le : (B : ℤ) ^ 2 - 4 * (B : ℤ) ≤ ((s : ℤ) + 11) ^ 2 - 4 * ((s : ℤ) + 11) := by
        nlinarith only [hBhiz, hBloz, hsz]
      have hA : 2 * (s : ℤ) ≤ (s : ℤ) ^ 2 - 54 * (s : ℤ) - 255 := by nlinarith only [hsz]
      have hpos : 0 < (M : ℤ) * ((s : ℤ) ^ 2 - 54 * (s : ℤ) - 255) - 48 * (s : ℤ) - 144 := by
        nlinarith only [hMz, hsz, hA]
      have hbig_eq :
          4 * (M : ℤ) * (s : ℤ) ^ 2 -
            3 * ((M : ℤ) * (((s : ℤ) + 11) ^ 2 - 4 * ((s : ℤ) + 11)) +
              16 * ((s : ℤ) + 3) + 8 * (M : ℤ)) =
          (M : ℤ) * ((s : ℤ) ^ 2 - 54 * (s : ℤ) - 255) - 48 * (s : ℤ) - 144 := by ring
      have hbig : 3 * ((M : ℤ) * (((s : ℤ) + 11) ^ 2 - 4 * ((s : ℤ) + 11)) +
          16 * ((s : ℤ) + 3) + 8 * (M : ℤ)) < 4 * (M : ℤ) * (s : ℤ) ^ 2 := by
        linarith only [hpos, hbig_eq]
      have hB4 : 4 * B ≤ B ^ 2 := by nlinarith only [hB_lo, hs_ge]
      have hsub_le : ((B ^ 2 - 4 * B : ℕ) : ℤ) = (B : ℤ) ^ 2 - 4 * (B : ℤ) := by
        rw [Nat.cast_sub hB4]; push_cast; ring
      have hgoal_z :
          3 * ((M : ℤ) * ((B ^ 2 - 4 * B : ℕ) : ℤ) + 16 * (B1 : ℤ) + 8 * (M : ℤ)) <
          4 * (M : ℤ) * (s : ℤ) ^ 2 := by
        rw [hsub_le]
        have hM_mul : (M : ℤ) * ((B : ℤ) ^ 2 - 4 * (B : ℤ)) ≤
            (M : ℤ) * (((s : ℤ) + 11) ^ 2 - 4 * ((s : ℤ) + 11)) :=
          mul_le_mul_of_nonneg_left hB2_le (by linarith only [hMz])
        linarith only [hbig, hM_mul, hB1z]
      exact_mod_cast hgoal_z
    have h2 : 4 * M * s ^ 2 ≤ 24 * M * q := by
      have hm_le := Nat.mul_le_mul_left (4 * M) hs_lo
      calc 4 * M * s ^ 2 = 4 * M * (s * s) := by ring
        _ ≤ 4 * M * (6 * q) := hm_le
        _ = 24 * M * q := by ring
    have h3 : 24 * M * q ≤ 24 * M * a + 48 * B1 + 24 * M := by
      have hm_le := Nat.mul_le_mul_left 24 hMa_exact
      linarith only [hm_le]
    have h4 : 3 * M * (B ^ 2 - 4 * B) < 24 * M * a := by linarith only [h1, h2, h3]
    have h5 : B ^ 2 - 4 * B < 8 * a := by
      have hrew1 : 3 * M * (B ^ 2 - 4 * B) = (3 * M) * (B ^ 2 - 4 * B) := rfl
      have hrew2 : 24 * M * a = (3 * M) * (8 * a) := by ring
      rw [hrew1, hrew2] at h4
      exact Nat.lt_of_mul_lt_mul_left h4
    omega
  obtain ⟨x1, x2, x3, x4, htri, hsum⟩ :=
    CauchyPolygonal.nathanson_cauchy_lemma a B hB_odd hlo h6a_lt
  refine conjecture2At_of_paired_jumps m n x1 x2 x3 x4 r b4 b5 (by omega) hr_le ?_
  rw [htri, hsum]
  change n = M * a + 2 * B + (if b4 then m + 5 else 0) + (if b5 then m + 6 else 0) + r
  dsimp only [B]; omega

/-! ### Part 3: Uniform Closure for All `m ≥ 20` (Zero Finite Certificates!) -/

/-- For all `m ≥ 20` and all `n : ℕ`, `Conjecture2At m n` holds unconditionally. -/
theorem conjecture2_all_m_ge_20 (m n : ℕ) (hm : 20 ≤ m) : Conjecture2At m n := by
  by_cases hbig : 650 * (3 * m - 3) ≤ n
  · exact conjecture2_large_ge_13 m n (by omega) hbig
  · by_cases hm40 : 40 ≤ m
    · refine conjecture2_quintic m n hm40 ?_
      have hmz : (40 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm40
      have hm2 : (1600 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith only [hmz]
      have hm3 : (64000 : ℤ) ≤ (m : ℤ) ^ 3 := by nlinarith only [hmz, hm2]
      have hm4 : (2560000 : ℤ) ≤ (m : ℤ) ^ 4 := by nlinarith only [hmz, hm3]
      have hz : 32 * (650 * (3 * (m : ℤ) - 3)) ≤ (m : ℤ) ^ 5 := by nlinarith only [hmz, hm4]
      have hnat : 32 * (650 * (3 * m - 3)) ≤ m ^ 5 := by
        have hc : ((32 * (650 * (3 * m - 3)) : ℕ) : ℤ) ≤ ((m ^ 5 : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 3 * m)]
          push_cast; exact hz
        exact_mod_cast hc
      omega
    · let L : ℕ := 3 * m
      by_cases hlow : n ≤ L
      · exact conjecture2_quadratic m n (by omega) (le_trans hlow (by dsimp only [L]; nlinarith only [hm]))
      · let U0 : ℕ := (m - 1) * (m - 4)
        have hmz : (20 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        have hLU0 : L ≤ U0 := by
          have hz : ((L : ℕ) : ℤ) ≤ ((U0 : ℕ) : ℤ) := by
            dsimp only [L, U0]
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
              Nat.cast_sub (by omega : 4 ≤ m)]
            push_cast; nlinarith only [hmz]
          exact_mod_cast hz
        have hcov0 : ∀ n', L ≤ n' → n' ≤ U0 → Conjecture2WindowFree m 3 5 n' := fun n' h1 h2 =>
          winFree_of_slack m 2 n' (by omega)
            (conjecture4_slack2_interval m n' (by omega) h1 h2)
        let X1 : ℕ := m - 9
        have hstep1 : (m + 3 - 1) * (X1 - 1) + 1 ≤ U0 - L := by
          have hz : (((m + 3 - 1) * (X1 - 1) + 1 : ℕ) : ℤ) ≤ ((U0 - L : ℕ) : ℤ) := by
            rw [Nat.cast_sub hLU0]
            dsimp only [U0, L, X1]
            rw [show m + 3 - 1 = m + 2 by omega, show m - 9 - 1 = m - 10 by omega]
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 10 ≤ m),
              Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]
            push_cast; nlinarith only [hmz]
          exact_mod_cast hz
        let U1 : ℕ := polygonalNumber (m + 4) X1 + U0
        have hcov1 : ∀ n', L ≤ n' → n' ≤ U1 → Conjecture2WindowFree m 4 5 n' :=
          conjecture2_buffer_extend m 3 5 L U0 X1 (by omega) (by omega) (by omega) hLU0 hstep1 hcov0
        have hU1_eq : 2 * ((U1 : ℤ) - (L : ℤ)) =
            (m : ℤ) ^ 3 - 15 * (m : ℤ) ^ 2 + 38 * (m : ℤ) + 170 := by
          have h2t : 2 * tri X1 = X1 * (X1 - 1) := two_mul_tri X1
          have hp : 2 * polygonalNumber (m + 4) X1 = (m + 2) * (X1 * (X1 - 1)) + 2 * X1 := by
            rw [polygonalNumber_eq_tri, show m + 4 - 2 = m + 2 by omega]
            calc 2 * ((m + 2) * tri X1 + X1)
                = (m + 2) * (2 * tri X1) + 2 * X1 := by ring
              _ = (m + 2) * (X1 * (X1 - 1)) + 2 * X1 := by rw [h2t]
          have hpz : 2 * (polygonalNumber (m + 4) X1 : ℤ) =
              ((m : ℤ) + 2) * (((m : ℤ) - 9) * ((m : ℤ) - 10)) + 2 * ((m : ℤ) - 9) := by
            have hc : ((2 * polygonalNumber (m + 4) X1 : ℕ) : ℤ) =
                (((m + 2) * (X1 * (X1 - 1)) + 2 * X1 : ℕ) : ℤ) := by exact_mod_cast hp
            rw [show X1 - 1 = m - 10 by omega] at hc
            dsimp only [X1] at hc
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 9 ≤ m),
              Nat.cast_sub (by omega : 10 ≤ m)] at hc
            push_cast at hc; linarith only [hc]
          have hU0z : (U0 : ℤ) = ((m : ℤ) - 1) * ((m : ℤ) - 4) := by
            dsimp only [U0]
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]
            push_cast; ring
          have hU1z : (U1 : ℤ) = (polygonalNumber (m + 4) X1 : ℤ) + (U0 : ℤ) := by
            dsimp only [U1]; push_cast; rfl
          have hLz : (L : ℤ) = 3 * (m : ℤ) := by dsimp only [L]; push_cast; ring
          linarith only [hpz, hU0z, hU1z, hLz]
        have hLU1 : L ≤ U1 := by
          have : 0 ≤ (m : ℤ) ^ 3 - 15 * (m : ℤ) ^ 2 + 38 * (m : ℤ) + 170 := by
            have hfac : (m : ℤ) ^ 3 - 15 * (m : ℤ) ^ 2 + 38 * (m : ℤ) + 170 =
                ((m : ℤ) - 20) * ((m : ℤ) ^ 2 + 5 * (m : ℤ) + 138) + 2930 := by ring
            rw [hfac]; nlinarith only [hmz]
          exact_mod_cast (by linarith only [hU1_eq, this] : (L : ℤ) ≤ (U1 : ℤ))
        let X2 : ℕ := (m * m - 18 * m + 88) / 2
        have h18m : 18 * m ≤ m * m := by nlinarith only [hm]
        have hX2_ub : 2 * (X2 : ℤ) ≤ (m : ℤ) ^ 2 - 18 * (m : ℤ) + 88 := by
          have hdiv : 2 * X2 ≤ m * m - 18 * m + 88 := Nat.mul_div_le _ _
          have hc : ((2 * X2 : ℕ) : ℤ) ≤ ((m * m - 18 * m + 88 : ℕ) : ℤ) := by exact_mod_cast hdiv
          rw [Nat.cast_add, Nat.cast_sub h18m] at hc
          push_cast at hc; linarith only [hc]
        have hX2_lb : (m : ℤ) ^ 2 - 18 * (m : ℤ) + 87 ≤ 2 * (X2 : ℤ) := by
          have hdiv : m * m - 18 * m + 88 ≤ 2 * X2 + 1 := by
            have hdm := Nat.div_add_mod (m * m - 18 * m + 88) 2
            have hml := Nat.mod_lt (m * m - 18 * m + 88) (by decide : 0 < 2)
            omega
          have hc : ((m * m - 18 * m + 88 : ℕ) : ℤ) ≤ ((2 * X2 + 1 : ℕ) : ℤ) := by exact_mod_cast hdiv
          rw [Nat.cast_add, Nat.cast_sub h18m] at hc
          push_cast at hc; linarith only [hc]
        have hX2_64 : (64 : ℤ) ≤ (X2 : ℤ) := by
          have hquad : (128 : ℤ) ≤ (m : ℤ) ^ 2 - 18 * (m : ℤ) + 88 := by nlinarith only [hmz]
          linarith only [hX2_lb, hquad]
        have hX2_pos : 1 ≤ X2 := by omega
        have hstep2 : (m + 4 - 1) * (X2 - 1) + 1 ≤ U1 - L := by
          have hz : 2 * (((m + 4 - 1) * (X2 - 1) + 1 : ℕ) : ℤ) ≤ 2 * ((U1 - L : ℕ) : ℤ) := by
            rw [Nat.cast_sub hLU1, hU1_eq]
            rw [show m + 4 - 1 = m + 3 by omega, Nat.cast_add, Nat.cast_mul,
              Nat.cast_sub hX2_pos]
            push_cast
            have hm3p : (0 : ℤ) ≤ (m : ℤ) + 3 := by linarith only [hmz]
            have hmul : ((m : ℤ) + 3) * (2 * (X2 : ℤ) - 2) ≤
                ((m : ℤ) + 3) * ((m : ℤ) ^ 2 - 18 * (m : ℤ) + 86) :=
              mul_le_mul_of_nonneg_left (by linarith only [hX2_ub]) hm3p
            have hdiff : ((m : ℤ) + 3) * ((m : ℤ) ^ 2 - 18 * (m : ℤ) + 86) + 2 ≤
                (m : ℤ) ^ 3 - 15 * (m : ℤ) ^ 2 + 38 * (m : ℤ) + 170 := by
              nlinarith only [hmz]
            linarith only [hmul, hdiff]
          omega
        let U2 : ℕ := polygonalNumber (m + 5) X2 + U1
        have hcov2 : ∀ n', L ≤ n' → n' ≤ U2 → Conjecture2WindowFree m 5 5 n' :=
          conjecture2_buffer_extend m 4 5 L U1 X2 (by omega) (by omega) (by omega) hLU1 hstep2 hcov1
        have hU2_ge : 650 * (3 * m - 3) ≤ U2 := by
          have h2t : 2 * tri X2 = X2 * (X2 - 1) := two_mul_tri X2
          have hp : 2 * polygonalNumber (m + 5) X2 = (m + 3) * (X2 * (X2 - 1)) + 2 * X2 := by
            rw [polygonalNumber_eq_tri, show m + 5 - 2 = m + 3 by omega]
            calc 2 * ((m + 3) * tri X2 + X2)
                = (m + 3) * (2 * tri X2) + 2 * X2 := by ring
              _ = (m + 3) * (X2 * (X2 - 1)) + 2 * X2 := by rw [h2t]
          have hprod : 63 * (X2 : ℤ) ≤ (X2 : ℤ) * ((X2 : ℤ) - 1) := by nlinarith only [hX2_64]
          have hX2_lin : 64 + 10 * ((m : ℤ) - 20) ≤ (X2 : ℤ) := by nlinarith only [hmz, hX2_lb]
          have hX2_sq : 4000 * (m : ℤ) ≤ ((m : ℤ) + 3) * ((X2 : ℤ) * ((X2 : ℤ) - 1)) := by
            have hmul1 : ((m : ℤ) + 3) * (63 * (X2 : ℤ)) ≤
                ((m : ℤ) + 3) * ((X2 : ℤ) * ((X2 : ℤ) - 1)) :=
              mul_le_mul_of_nonneg_left hprod (by linarith only [hmz])
            have hmul2 : 4000 * (m : ℤ) ≤ ((m : ℤ) + 3) * (63 * (X2 : ℤ)) := by
              nlinarith only [hmz, hX2_lin]
            linarith only [hmul1, hmul2]
          have hpc : 2 * (polygonalNumber (m + 5) X2 : ℤ) =
              ((m : ℤ) + 3) * ((X2 : ℤ) * ((X2 : ℤ) - 1)) + 2 * (X2 : ℤ) := by
            have hc : ((2 * polygonalNumber (m + 5) X2 : ℕ) : ℤ) =
                (((m + 3) * (X2 * (X2 - 1)) + 2 * X2 : ℕ) : ℤ) := by exact_mod_cast hp
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hX2_pos] at hc
            push_cast at hc; linarith only [hc]
          have hU2z : (U2 : ℤ) = (polygonalNumber (m + 5) X2 : ℤ) + (U1 : ℤ) := by
            dsimp only [U2]; push_cast; rfl
          have hU1nn : (0 : ℤ) ≤ (U1 : ℤ) := by positivity
          have hU2_z : 2 * (650 * (3 * (m : ℤ) - 3)) ≤ 2 * (U2 : ℤ) := by
            linarith only [hX2_sq, hpc, hU2z, hU1nn, hX2_64]
          have hc : 2 * (650 * (3 * m - 3)) ≤ 2 * U2 := by
            have hz' : ((2 * (650 * (3 * m - 3)) : ℕ) : ℤ) ≤ ((2 * U2 : ℕ) : ℤ) := by
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 3 * m)]
              push_cast; exact hU2_z
            exact_mod_cast hz'
          omega
        exact winFree_to_c2 (hcov2 n (by omega) (by omega))


/-! ### Part 4: Compact Residue-Table Large-`n` Engine for `m ∈ {8, 9, 10, 11, 12}` -/

private def evalMidList (m : ℕ) (mid : List ℕ) (idx : ℕ) : ℕ :=
  match mid with
  | [] => 0
  | x :: xs => polygonalNumber (m + 5 + idx) x + evalMidList m xs (idx + 1)

private lemma sum_range_mid_eq_evalMidList (m : ℕ) :
    ∀ (mid : List ℕ) (idx len : ℕ), mid.length ≤ len →
      ∑ k ∈ Finset.range len, polygonalNumber (m + (4 + (idx + k)) + 1) (mid.getD k 0) =
        evalMidList m mid idx
  | [], idx, len, _ => by
      simp only [evalMidList]
      exact Finset.sum_eq_zero fun k _ => by simp
  | _ :: _, _, 0, hlen => by simp at hlen
  | x :: xs, idx, len + 1, hlen => by
      rw [Finset.sum_range_succ']
      have h0 : polygonalNumber (m + (4 + (idx + 0)) + 1) ((x :: xs).getD 0 0) =
          polygonalNumber (m + 5 + idx) x := by
        simp [show m + (4 + idx) + 1 = m + 5 + idx by omega]
      have hrec := sum_range_mid_eq_evalMidList m xs (idx + 1) len (by simpa using hlen)
      have hshift :
          ∑ k ∈ Finset.range len,
              polygonalNumber (m + (4 + (idx + (k + 1))) + 1) ((x :: xs).getD (k + 1) 0) =
          ∑ k ∈ Finset.range len,
              polygonalNumber (m + (4 + ((idx + 1) + k)) + 1) (xs.getD k 0) :=
        Finset.sum_congr rfl fun k _ => by
          have : idx + (k + 1) = idx + 1 + k := by omega
          simp [this]
      rw [hshift, hrec, h0, add_comm]
      rfl

private def checkRow (m M maxJ maxKw maxVal u : ℕ) (row : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (j, kw, val, mid) := row
  (j ≤ maxJ) && (kw ≤ maxKw) && (val ≤ maxVal) &&
  (mid.length ≤ m - 8) && (evalMidList m mid 0 == val) && (u + M * kw == 4 * j + val)

private def checkRows (m M maxJ maxKw maxVal : ℕ) :
    Nat → List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | u, r :: rs => checkRow m M maxJ maxKw maxVal u r && checkRows m M maxJ maxKw maxVal (u + 1) rs

private lemma checkRows_get {m M maxJ maxKw maxVal : ℕ} :
    ∀ (rows : List (ℕ × ℕ × ℕ × List ℕ)) (start i : ℕ),
      checkRows m M maxJ maxKw maxVal start rows = true →
      (hi : i < rows.length) →
      checkRow m M maxJ maxKw maxVal (start + i) (rows.get ⟨i, hi⟩) = true
  | [], _, _, _, hi => by simp at hi
  | _ :: _, start, 0, h, _ => by
      simp only [checkRows, Bool.and_eq_true] at h
      simpa using h.1
  | _ :: rs, start, i + 1, h, hi => by
      simp only [checkRows, Bool.and_eq_true] at h
      have hi' : i < rs.length := by simpa using hi
      have hrec := checkRows_get rs (start + 1) i h.2 hi'
      simpa [show start + 1 + i = start + (i + 1) by omega] using hrec

private lemma conjecture2_paired_small_m_large
    (m q0 s0 maxJ maxKw maxVal : ℕ) (rows : List (ℕ × ℕ × ℕ × List ℕ))
    (hm : 8 ≤ m)
    (hlen : rows.length = 3 * m - 3)
    (hrows : checkRows m (3 * m - 3) maxJ maxKw maxVal 0 rows = true)
    (hs0_le : s0 * s0 ≤ 6 * q0)
    (hq_margin : ∀ s : ℕ, s0 ≤ s →
      3 * ((3 * m - 3) * ((s + (3 + 2 * maxJ)) ^ 2 - 4 * (s + (3 + 2 * maxJ))) +
           16 * (s + (3 + 2 * maxJ)) + 8 * maxVal) <
      4 * (3 * m - 3) * s ^ 2)
    (h2B_le : ∀ s : ℕ, s0 ≤ s →
      2 * (s + (3 + 2 * maxJ)) + maxVal + (3 * m - 3) * maxKw < (3 * m - 3) * (s ^ 2 / 6)) :
    ∀ n : ℕ, (3 * m - 3) * q0 ≤ n → Conjecture2At m n := by
  intro n hn
  let M : ℕ := 3 * m - 3
  have hM_pos : 0 < M := by omega
  let q : ℕ := n / M
  have hq_ge : q0 ≤ q :=
    (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact hn)
  let s : ℕ := Nat.sqrt (6 * q)
  have hs_lo : s * s ≤ 6 * q := Nat.sqrt_le (6 * q)
  have hs_hi : 6 * q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (6 * q)
  have hs_ge : s0 ≤ s :=
    Nat.le_sqrt.mpr (le_trans hs0_le (Nat.mul_le_mul_left 6 hq_ge))
  let B1 : ℕ := if (s + 2) % 2 = 1 then s + 2 else s + 3
  have hB1_odd : B1 % 2 = 1 := by dsimp only [B1]; split_ifs <;> omega
  have hB1_lo : s + 2 ≤ B1 := by dsimp only [B1]; split_ifs <;> omega
  have hB1_hi : B1 ≤ s + 3 := by dsimp only [B1]; split_ifs <;> omega
  have hMq_le_n : M * q ≤ n := Nat.mul_div_le n M
  have hdiv_s : s ^ 2 / 6 ≤ q := by
    have hsq : s ^ 2 = s * s := by ring
    omega
  have hM_q_big : 2 * (s + (3 + 2 * maxJ)) + maxVal + M * maxKw < M * q :=
    lt_of_lt_of_le (h2B_le s hs_ge) (Nat.mul_le_mul_left M hdiv_s)
  have h2B1_le_n : 2 * B1 ≤ n := by omega
  let a1 : ℕ := (n - 2 * B1) / M
  let u : ℕ := (n - 2 * B1) % M
  have hdiv1 : M * a1 + u = n - 2 * B1 := Nat.div_add_mod (n - 2 * B1) M
  have hu_lt : u < M := Nat.mod_lt _ hM_pos
  let row := rows.get ⟨u, by rw [hlen]; exact hu_lt⟩
  have hchk := checkRows_get rows 0 u hrows (by rw [hlen]; exact hu_lt)
  simp only [zero_add] at hchk
  rcases hrow_eq : row with ⟨j, kw, val, mid⟩
  change checkRow m M maxJ maxKw maxVal u row = true at hchk
  rw [hrow_eq] at hchk
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hj_le, hkw_le⟩, hval_le⟩, hmlen⟩, hmeval⟩, hu_eq⟩
  let B : ℕ := B1 + 2 * j
  have hB_odd : B % 2 = 1 := by omega
  have hB_lo : s + 2 ≤ B := by omega
  have hB_hi : B ≤ s + (3 + 2 * maxJ) := by omega
  have ha1_ge_kw : kw ≤ a1 := by
    have hkw_mul : M * kw ≤ M * maxKw := Nat.mul_le_mul_left M hkw_le
    have hlt_a1 : M * kw < M * (a1 + 1) := by
      have : M * (a1 + 1) = M * a1 + M := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt_a1
    omega
  let a : ℕ := a1 - kw
  have hMa_eq : M * a + 2 * B + val = n := by
    have h1 : M * a + M * kw = M * a1 := by
      rw [← mul_add, Nat.sub_add_cancel ha1_ge_kw]
    omega
  have h6a_lt : 6 * a < B ^ 2 - B + 4 := by
    have ha_le_q : a ≤ q := by
      have : a1 ≤ q := Nat.div_le_div_right (Nat.sub_le n (2 * B1))
      omega
    have h1 : (s + 1) * (s + 1) ≤ (B - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B - 1) * (B - 1) ≤ B ^ 2 - B + 4 := by
      have hsq : (B : ℤ) ^ 2 = ((B : ℤ) - 1) ^ 2 + 2 * ((B : ℤ) - 1) + 1 := by ring
      have hle : B ≤ B ^ 2 := by rw [sq]; exact Nat.le_mul_self B
      zify [hle, show 1 ≤ B by omega]; nlinarith only [hsq]
    omega
  have hlo : B ^ 2 < 8 * a + 4 * B := by
    have hm_s := hq_margin s hs_ge
    have hB2_mono : B ^ 2 - 4 * B ≤ (s + (3 + 2 * maxJ)) ^ 2 - 4 * (s + (3 + 2 * maxJ)) := by
      set C := s + (3 + 2 * maxJ)
      by_cases hB4 : 4 ≤ B
      · have h2B_ge : 4 * B ≤ B ^ 2 := by nlinarith only [hB4]
        have h2C_ge : 4 * C ≤ C ^ 2 := by nlinarith only [hB4, hB_hi]
        zify [h2B_ge, h2C_ge]
        have hBC : (B : ℤ) ≤ (C : ℤ) := by exact_mod_cast hB_hi
        have hB4z : (4 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB4
        nlinarith only [hBC, hB4z]
      · have : B ^ 2 - 4 * B = 0 := by
          have : B ^ 2 ≤ 4 * B := by nlinarith only [hB4]
          omega
        omega
    have hM_a_lb : M * q ≤ M * a + 2 * (s + (3 + 2 * maxJ)) + maxVal := by omega
    have h1 : 3 * (M * (B ^ 2 - 4 * B) + 16 * (s + (3 + 2 * maxJ)) + 8 * maxVal) <
        4 * M * s ^ 2 := by
      have hm_le := Nat.mul_le_mul_left M hB2_mono
      linarith only [hm_s, hm_le]
    have h2 : 4 * M * s ^ 2 ≤ 24 * M * q := by
      have hm_le := Nat.mul_le_mul_left (4 * M) hs_lo
      calc 4 * M * s ^ 2 = 4 * M * (s * s) := by ring
        _ ≤ 4 * M * (6 * q) := hm_le
        _ = 24 * M * q := by ring
    have h3 : 24 * M * q ≤ 24 * M * a + 48 * (s + (3 + 2 * maxJ)) + 24 * maxVal := by
      have hm_le := Nat.mul_le_mul_left 24 hM_a_lb
      linarith only [hm_le]
    have h4 : 3 * M * (B ^ 2 - 4 * B) < 24 * M * a := by linarith only [h1, h2, h3]
    have h5 : B ^ 2 - 4 * B < 8 * a := by
      have hrew1 : 3 * M * (B ^ 2 - 4 * B) = (3 * M) * (B ^ 2 - 4 * B) := rfl
      have hrew2 : 24 * M * a = (3 * M) * (8 * a) := by ring
      rw [hrew1, hrew2] at h4
      exact Nat.lt_of_mul_lt_mul_left h4
    omega
  obtain ⟨x1, x2, x3, x4, htri, hsum⟩ :=
    CauchyPolygonal.nathanson_cauchy_lemma a B hB_odd hlo h6a_lt
  refine conjecture2At_of_paired_nathanson m n x1 x2 x3 x4 (fun k => mid.getD k 0) hm ?_
  have hmid_eq := sum_range_mid_eq_evalMidList m mid 0 (m - 8) hmlen
  simp only [zero_add] at hmid_eq
  rw [hmid_eq, hmeval, htri, hsum]
  change n = M * a + 2 * B + val
  omega

private def rows_m8 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (0, 0, 0, []), (16, 3, 0, []),
  (11, 2, 0, []), (6, 1, 0, []),
  (1, 0, 0, []), (17, 3, 0, []),
  (12, 2, 0, []), (7, 1, 0, []),
  (2, 0, 0, []), (18, 3, 0, []),
  (13, 2, 0, []), (8, 1, 0, []),
  (3, 0, 0, []), (19, 3, 0, []),
  (14, 2, 0, []), (9, 1, 0, []),
  (4, 0, 0, []), (20, 3, 0, []),
  (15, 2, 0, []), (10, 1, 0, []),
  (5, 0, 0, [])
]

private lemma rows_m8_ok : checkRows 8 21 20 3 0 0 rows_m8 = true := by decide

private lemma conjecture2_m8_large (n : ℕ) (hn : 251412 ≤ n) : Conjecture2At 8 n :=
  conjecture2_paired_small_m_large 8 11972 268 20 3 0 rows_m8
    (by decide) (by decide) rows_m8_ok (by decide)
    (fun s hs => by
      have hz : ((3 * (21 * ((s + 43) ^ 2 - 4 * (s + 43)) +
          16 * (s + 43) + 8 * 0) : ℕ) : ℤ) < ((4 * 21 * s ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub (by nlinarith only [hs] : 4 * (s + 43) ≤ (s + 43) ^ 2)]
        push_cast; nlinarith only [show (268 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    (fun s hs => by
      have hdiv_nat : s ^ 2 ≤ 6 * (s ^ 2 / 6) + 5 := by
        have hdm := Nat.div_add_mod (s ^ 2) 6
        have hml := Nat.mod_lt (s ^ 2) (by decide : 0 < 6)
        omega
      have hdiv : (s : ℤ) ^ 2 - 5 ≤ 6 * ((s ^ 2 / 6 : ℕ) : ℤ) := by
        have hc : ((s ^ 2 : ℕ) : ℤ) ≤ ((6 * (s ^ 2 / 6) + 5 : ℕ) : ℤ) := by exact_mod_cast hdiv_nat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
        linarith only [hc]
      have hz : ((2 * (s + 43) + 0 + 63 : ℕ) : ℤ) <
          ((21 * (s ^ 2 / 6) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
        nlinarith only [hdiv, show (268 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    n hn

private def rows_m9 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (0, 0, 0, [0]), (0, 0, 1, [1]),
  (3, 1, 14, [2]), (3, 2, 39, [3]),
  (1, 0, 0, [0]), (1, 0, 1, [1]),
  (4, 1, 14, [2]), (4, 2, 39, [3]),
  (2, 0, 0, [0]), (2, 0, 1, [1]),
  (5, 1, 14, [2]), (5, 2, 39, [3]),
  (3, 0, 0, [0]), (3, 0, 1, [1]),
  (0, 0, 14, [2]), (0, 1, 39, [3]),
  (4, 0, 0, [0]), (4, 0, 1, [1]),
  (1, 0, 14, [2]), (1, 1, 39, [3]),
  (5, 0, 0, [0]), (5, 0, 1, [1]),
  (2, 0, 14, [2]), (2, 1, 39, [3])
]

private lemma rows_m9_ok : checkRows 9 24 5 2 39 0 rows_m9 = true := by decide

private lemma conjecture2_m9_large (n : ℕ) (hn : 21936 ≤ n) : Conjecture2At 9 n :=
  conjecture2_paired_small_m_large 9 914 74 5 2 39 rows_m9
    (by decide) (by decide) rows_m9_ok (by decide)
    (fun s hs => by
      have hz : ((3 * (24 * ((s + 13) ^ 2 - 4 * (s + 13)) +
          16 * (s + 13) + 8 * 39) : ℕ) : ℤ) < ((4 * 24 * s ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub (by nlinarith only [hs] : 4 * (s + 13) ≤ (s + 13) ^ 2)]
        push_cast; nlinarith only [show (74 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    (fun s hs => by
      have hdiv_nat : s ^ 2 ≤ 6 * (s ^ 2 / 6) + 5 := by
        have hdm := Nat.div_add_mod (s ^ 2) 6
        have hml := Nat.mod_lt (s ^ 2) (by decide : 0 < 6)
        omega
      have hdiv : (s : ℤ) ^ 2 - 5 ≤ 6 * ((s ^ 2 / 6 : ℕ) : ℤ) := by
        have hc : ((s ^ 2 : ℕ) : ℤ) ≤ ((6 * (s ^ 2 / 6) + 5 : ℕ) : ℤ) := by exact_mod_cast hdiv_nat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
        linarith only [hc]
      have hz : ((2 * (s + 13) + 39 + 48 : ℕ) : ℤ) <
          ((24 * (s ^ 2 / 6) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith only [hdiv, show (74 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    n hn

private def rows_m10 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (0, 0, 0, [0, 0]), (0, 0, 1, [1, 0]),
  (0, 0, 2, [1, 1]), (7, 1, 2, [1, 1]),
  (0, 1, 31, [2, 2]), (1, 0, 1, [1, 0]),
  (1, 0, 2, [1, 1]), (8, 1, 2, [1, 1]),
  (1, 1, 31, [2, 2]), (2, 0, 1, [1, 0]),
  (2, 0, 2, [1, 1]), (9, 1, 2, [1, 1]),
  (2, 1, 31, [2, 2]), (3, 0, 1, [1, 0]),
  (3, 0, 2, [1, 1]), (0, 0, 15, [2, 0]),
  (0, 0, 16, [2, 1]), (0, 0, 17, [1, 2]),
  (4, 0, 2, [1, 1]), (1, 0, 15, [2, 0]),
  (1, 0, 16, [2, 1]), (1, 0, 17, [1, 2]),
  (5, 0, 2, [1, 1]), (2, 0, 15, [2, 0]),
  (2, 0, 16, [2, 1]), (2, 0, 17, [1, 2]),
  (6, 0, 2, [1, 1])
]

private lemma rows_m10_ok : checkRows 10 27 9 1 31 0 rows_m10 = true := by decide

private lemma conjecture2_m10_large (n : ℕ) (hn : 70362 ≤ n) : Conjecture2At 10 n :=
  conjecture2_paired_small_m_large 10 2606 125 9 1 31 rows_m10
    (by decide) (by decide) rows_m10_ok (by decide)
    (fun s hs => by
      have hz : ((3 * (27 * ((s + 21) ^ 2 - 4 * (s + 21)) +
          16 * (s + 21) + 8 * 31) : ℕ) : ℤ) < ((4 * 27 * s ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub (by nlinarith only [hs] : 4 * (s + 21) ≤ (s + 21) ^ 2)]
        push_cast; nlinarith only [show (125 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    (fun s hs => by
      have hdiv_nat : s ^ 2 ≤ 6 * (s ^ 2 / 6) + 5 := by
        have hdm := Nat.div_add_mod (s ^ 2) 6
        have hml := Nat.mod_lt (s ^ 2) (by decide : 0 < 6)
        omega
      have hdiv : (s : ℤ) ^ 2 - 5 ≤ 6 * ((s ^ 2 / 6 : ℕ) : ℤ) := by
        have hc : ((s ^ 2 : ℕ) : ℤ) ≤ ((6 * (s ^ 2 / 6) + 5 : ℕ) : ℤ) := by exact_mod_cast hdiv_nat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
        linarith only [hc]
      have hz : ((2 * (s + 21) + 31 + 27 : ℕ) : ℤ) <
          ((27 * (s ^ 2 / 6) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith only [hdiv, show (125 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    n hn

private def rows_m11 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (0, 0, 0, [0, 0, 0]), (0, 0, 1, [0, 0, 1]),
  (4, 1, 16, [2, 0, 0]), (0, 1, 33, [2, 2, 0]),
  (0, 1, 34, [2, 2, 1]), (1, 0, 1, [0, 0, 1]),
  (5, 1, 16, [2, 0, 0]), (1, 1, 33, [2, 2, 0]),
  (1, 1, 34, [2, 2, 1]), (2, 0, 1, [0, 0, 1]),
  (6, 1, 16, [2, 0, 0]), (2, 1, 33, [2, 2, 0]),
  (2, 1, 34, [2, 2, 1]), (3, 0, 1, [0, 0, 1]),
  (7, 1, 16, [2, 0, 0]), (3, 1, 33, [2, 2, 0]),
  (0, 0, 16, [2, 0, 0]), (0, 0, 17, [2, 0, 1]),
  (0, 0, 18, [0, 2, 1]), (4, 1, 33, [2, 2, 0]),
  (1, 0, 16, [2, 0, 0]), (1, 0, 17, [2, 0, 1]),
  (1, 0, 18, [0, 2, 1]), (5, 1, 33, [2, 2, 0]),
  (2, 0, 16, [2, 0, 0]), (2, 0, 17, [2, 0, 1]),
  (2, 0, 18, [0, 2, 1]), (6, 1, 33, [2, 2, 0]),
  (3, 0, 16, [2, 0, 0]), (3, 0, 17, [2, 0, 1])
]

private lemma rows_m11_ok : checkRows 11 30 7 1 34 0 rows_m11 = true := by decide

private lemma conjecture2_m11_large (n : ℕ) (hn : 49050 ≤ n) : Conjecture2At 11 n :=
  conjecture2_paired_small_m_large 11 1635 99 7 1 34 rows_m11
    (by decide) (by decide) rows_m11_ok (by decide)
    (fun s hs => by
      have hz : ((3 * (30 * ((s + 17) ^ 2 - 4 * (s + 17)) +
          16 * (s + 17) + 8 * 34) : ℕ) : ℤ) < ((4 * 30 * s ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub (by nlinarith only [hs] : 4 * (s + 17) ≤ (s + 17) ^ 2)]
        push_cast; nlinarith only [show (99 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    (fun s hs => by
      have hdiv_nat : s ^ 2 ≤ 6 * (s ^ 2 / 6) + 5 := by
        have hdm := Nat.div_add_mod (s ^ 2) 6
        have hml := Nat.mod_lt (s ^ 2) (by decide : 0 < 6)
        omega
      have hdiv : (s : ℤ) ^ 2 - 5 ≤ 6 * ((s ^ 2 / 6 : ℕ) : ℤ) := by
        have hc : ((s ^ 2 : ℕ) : ℤ) ≤ ((6 * (s ^ 2 / 6) + 5 : ℕ) : ℤ) := by exact_mod_cast hdiv_nat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
        linarith only [hc]
      have hz : ((2 * (s + 17) + 34 + 30 : ℕ) : ℤ) <
          ((30 * (s ^ 2 / 6) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith only [hdiv, show (99 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    n hn

private def rows_m12 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (0, 0, 0, [0, 0, 0, 0]), (0, 0, 1, [0, 0, 1, 0]),
  (0, 0, 2, [0, 0, 1, 1]), (0, 1, 36, [2, 2, 1, 0]),
  (0, 1, 37, [2, 2, 1, 1]), (1, 0, 1, [0, 0, 1, 0]),
  (1, 0, 2, [0, 0, 1, 1]), (1, 1, 36, [2, 2, 1, 0]),
  (1, 1, 37, [2, 2, 1, 1]), (2, 0, 1, [0, 0, 1, 0]),
  (2, 0, 2, [0, 0, 1, 1]), (2, 1, 36, [2, 2, 1, 0]),
  (2, 1, 37, [2, 2, 1, 1]), (3, 0, 1, [0, 0, 1, 0]),
  (3, 0, 2, [0, 0, 1, 1]), (3, 1, 36, [2, 2, 1, 0]),
  (3, 1, 37, [2, 2, 1, 1]), (0, 0, 17, [2, 0, 0, 0]),
  (0, 0, 18, [2, 0, 1, 0]), (0, 0, 19, [2, 0, 1, 1]),
  (0, 0, 20, [0, 2, 1, 1]), (1, 0, 17, [2, 0, 0, 0]),
  (1, 0, 18, [2, 0, 1, 0]), (1, 0, 19, [2, 0, 1, 1]),
  (1, 0, 20, [0, 2, 1, 1]), (2, 0, 17, [2, 0, 0, 0]),
  (2, 0, 18, [2, 0, 1, 0]), (2, 0, 19, [2, 0, 1, 1]),
  (2, 0, 20, [0, 2, 1, 1]), (3, 0, 17, [2, 0, 0, 0]),
  (3, 0, 18, [2, 0, 1, 0]), (3, 0, 19, [2, 0, 1, 1]),
  (3, 0, 20, [0, 2, 1, 1])
]

private lemma rows_m12_ok : checkRows 12 33 3 1 37 0 rows_m12 = true := by decide

private lemma conjecture2_m12_large (n : ℕ) (hn : 12705 ≤ n) : Conjecture2At 12 n :=
  conjecture2_paired_small_m_large 12 385 48 3 1 37 rows_m12
    (by decide) (by decide) rows_m12_ok (by decide)
    (fun s hs => by
      have hz : ((3 * (33 * ((s + 9) ^ 2 - 4 * (s + 9)) +
          16 * (s + 9) + 8 * 37) : ℕ) : ℤ) < ((4 * 33 * s ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub (by nlinarith only [hs] : 4 * (s + 9) ≤ (s + 9) ^ 2)]
        push_cast; nlinarith only [show (48 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    (fun s hs => by
      have hdiv_nat : s ^ 2 ≤ 6 * (s ^ 2 / 6) + 5 := by
        have hdm := Nat.div_add_mod (s ^ 2) 6
        have hml := Nat.mod_lt (s ^ 2) (by decide : 0 < 6)
        omega
      have hdiv : (s : ℤ) ^ 2 - 5 ≤ 6 * ((s ^ 2 / 6 : ℕ) : ℤ) := by
        have hc : ((s ^ 2 : ℕ) : ℤ) ≤ ((6 * (s ^ 2 / 6) + 5 : ℕ) : ℤ) := by exact_mod_cast hdiv_nat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
        linarith only [hc]
      have hz : ((2 * (s + 9) + 37 + 33 : ℕ) : ℤ) <
          ((33 * (s ^ 2 / 6) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith only [hdiv, show (48 : ℤ) ≤ s by exact_mod_cast hs]
      exact_mod_cast hz)
    n hn


/-! ### Part 5: Tiny `[2m, U₀]` Prefix Bases + `conjecture2_buffer_extend` for `m ∈ {8..19}` -/

private def evalPrefix (m : ℕ) (ws : List ℕ) (idx : ℕ) : ℕ :=
  match ws with
  | [] => 0
  | x :: xs => polygonalNumber (m + idx + 1) x + evalPrefix m xs (idx + 1)

private lemma sum_range_prefix_eq_evalPrefix (m : ℕ) :
    ∀ (ws : List ℕ) (idx len : ℕ), ws.length ≤ len →
      ∑ k ∈ Finset.range len, polygonalNumber (m + (idx + k) + 1) (ws.getD k 0) =
        evalPrefix m ws idx
  | [], idx, len, _ => by
      simp only [evalPrefix]
      exact Finset.sum_eq_zero fun k _ => by simp
  | _ :: _, _, 0, hlen => by simp at hlen
  | x :: xs, idx, len + 1, hlen => by
      rw [Finset.sum_range_succ']
      have h0 : polygonalNumber (m + (idx + 0) + 1) ((x :: xs).getD 0 0) =
          polygonalNumber (m + idx + 1) x := by simp
      have hrec := sum_range_prefix_eq_evalPrefix m xs (idx + 1) len (by simpa using hlen)
      have hshift :
          ∑ k ∈ Finset.range len,
              polygonalNumber (m + (idx + (k + 1)) + 1) ((x :: xs).getD (k + 1) 0) =
          ∑ k ∈ Finset.range len,
              polygonalNumber (m + ((idx + 1) + k) + 1) (xs.getD k 0) :=
        Finset.sum_congr rfl fun k _ => by
          have : idx + (k + 1) = idx + 1 + k := by omega
          simp [this]
      rw [hshift, hrec, h0, add_comm]
      rfl

private def checkPrefixList (m bk : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | cur, w :: ws =>
      (w.length ≤ bk) && (evalPrefix m w 0 == cur) && checkPrefixList m bk (cur + 1) ws

private lemma windowFree_of_checkPrefixList (m bk L : ℕ) (wits : List (List ℕ))
    (hbm : bk ≤ m) (hchk : checkPrefixList m bk L wits = true) :
    ∀ n : ℕ, L ≤ n → n < L + wits.length → Conjecture2WindowFree m bk m n := by
  induction wits generalizing L with
  | nil => intro n h1 h2; simp at h2; omega
  | cons w ws ih =>
      intro n h1 h2
      simp only [checkPrefixList, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hwlen, hweval⟩, hrest⟩
      by_cases heq : n = L
      · subst heq
        refine ⟨fun i => w.getD i.val 0, ?_, ?_⟩
        · intro i hlo _
          exact List.getD_eq_default w 0 (by omega)
        · have hsum : (∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (w.getD i.val 0)) =
              ∑ k ∈ Finset.range m, polygonalNumber (m + k + 1) (w.getD k 0) :=
            Fin.sum_univ_eq_sum_range (fun k => polygonalNumber (m + k + 1) (w.getD k 0)) m
          rw [hsum]
          have hrep := sum_range_prefix_eq_evalPrefix m w 0 m (le_trans hwlen hbm)
          simp only [zero_add] at hrep
          rw [hrep, hweval]
      · exact ih (L + 1) hrest n (by omega) (by simp at h2; omega)

private def wits_m8_c0 : List (List ℕ) := [
  [0, 0, 0, 1, 1, 2], [0, 0, 1, 1, 1, 2], [0, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 2], [2, 0, 2, 0, 0, 0], [0, 2, 2, 0, 0, 0],
  [0, 2, 0, 2, 0, 0], [0, 0, 2, 2, 0, 0], [0, 0, 2, 0, 2, 0], [0, 0, 0, 2, 2, 0], [0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 2, 2],
  [0, 0, 0, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 0, 3, 0, 0, 0], [0, 0, 3, 0, 0, 1], [0, 0, 3, 0, 1, 1], [0, 0, 0, 3, 0, 0],
  [0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 1, 1], [0, 0, 0, 0, 3, 0], [0, 0, 0, 0, 3, 1], [0, 0, 0, 1, 3, 1], [0, 0, 0, 0, 0, 3],
  [0, 0, 0, 0, 1, 3], [0, 0, 0, 1, 1, 3], [0, 0, 1, 1, 1, 3], [0, 0, 3, 0, 2, 0], [0, 0, 2, 3, 0, 0], [0, 0, 2, 3, 0, 1],
  [0, 0, 0, 3, 2, 0], [0, 0, 0, 3, 0, 2], [0, 0, 0, 2, 3, 0], [0, 0, 0, 2, 3, 1], [0, 0, 0, 0, 3, 2], [0, 0, 0, 1, 3, 2],
  [0, 0, 0, 0, 2, 3], [0, 0, 0, 1, 2, 3], [0, 0, 1, 1, 2, 3], [0, 0, 3, 2, 2, 0], [0, 0, 3, 2, 0, 2], [0, 0, 2, 3, 2, 0],
  [0, 0, 2, 3, 0, 2], [0, 0, 2, 2, 3, 0], [0, 0, 0, 3, 2, 2], [0, 0, 1, 3, 2, 2], [0, 0, 0, 2, 3, 2], [0, 0, 1, 2, 3, 2],
  [0, 0, 0, 2, 2, 3], [0, 0, 0, 4, 0, 1], [0, 0, 0, 4, 1, 1], [0, 0, 1, 4, 1, 1], [0, 0, 3, 1, 3, 1], [0, 0, 0, 3, 3, 0],
  [0, 0, 0, 0, 4, 0], [0, 0, 0, 0, 4, 1], [0, 0, 0, 1, 4, 1], [0, 0, 0, 3, 1, 3], [0, 0, 1, 3, 1, 3], [0, 0, 0, 0, 3, 3],
  [0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 1, 4], [0, 0, 0, 1, 1, 4]
]

private lemma wits_m8_c0_ok : checkPrefixList 8 6 16 wits_m8_c0 = true := by decide

private lemma wits_m8_c0_len : wits_m8_c0.length = 63 := by decide

private def wits_m8_c1 : List (List ℕ) := [
  [0, 0, 0, 4, 1, 2], [0, 0, 1, 4, 1, 2], [0, 0, 2, 0, 4, 0], [0, 0, 0, 2, 4, 0], [0, 0, 0, 2, 4, 1], [0, 0, 0, 0, 4, 2],
  [0, 0, 0, 1, 4, 2], [0, 0, 1, 1, 4, 2], [0, 0, 0, 2, 3, 3], [0, 0, 0, 2, 0, 4], [0, 0, 0, 0, 2, 4], [0, 0, 0, 1, 2, 4],
  [0, 0, 0, 4, 2, 2], [0, 0, 1, 4, 2, 2], [0, 0, 2, 2, 4, 0], [0, 0, 2, 2, 4, 1], [0, 0, 2, 0, 4, 2], [0, 0, 0, 2, 4, 2],
  [0, 0, 1, 2, 4, 2], [0, 0, 2, 2, 3, 3], [0, 0, 2, 2, 0, 4], [0, 0, 0, 4, 3, 0], [0, 0, 0, 2, 2, 4], [0, 0, 1, 2, 2, 4],
  [0, 0, 0, 3, 4, 0], [0, 0, 0, 3, 4, 1], [0, 0, 0, 5, 0, 0], [0, 0, 0, 5, 0, 1], [0, 0, 0, 5, 1, 1], [0, 0, 0, 3, 3, 3],
  [0, 0, 0, 0, 4, 3], [0, 0, 0, 1, 4, 3], [0, 0, 1, 1, 4, 3], [0, 0, 0, 0, 3, 4], [0, 0, 0, 1, 3, 4], [0, 0, 0, 4, 3, 2],
  [0, 0, 0, 0, 5, 0], [0, 0, 0, 0, 5, 1], [0, 0, 0, 1, 5, 1], [0, 0, 0, 5, 2, 0], [0, 0, 0, 5, 0, 2], [0, 0, 0, 5, 1, 2],
  [0, 0, 0, 2, 4, 3], [0, 0, 0, 3, 2, 4], [0, 0, 1, 3, 2, 4], [0, 0, 0, 2, 3, 4], [0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 1, 5],
  [0, 0, 0, 1, 1, 5], [0, 0, 0, 2, 5, 1], [0, 0, 0, 0, 5, 2], [0, 0, 0, 1, 5, 2], [0, 0, 1, 1, 5, 2], [0, 0, 0, 5, 2, 2],
  [0, 0, 1, 5, 2, 2], [0, 0, 0, 4, 4, 0], [0, 0, 0, 4, 4, 1], [0, 0, 1, 4, 4, 1], [0, 0, 0, 2, 0, 5], [0, 0, 0, 0, 2, 5],
  [0, 0, 0, 1, 2, 5], [0, 0, 0, 4, 0, 4], [0, 0, 0, 2, 5, 2]
]

private lemma wits_m8_c1_ok : checkPrefixList 8 6 79 wits_m8_c1 = true := by decide

private lemma wits_m8_c1_len : wits_m8_c1.length = 63 := by decide

private def wits_m8_c2 : List (List ℕ) := [
  [0, 0, 0, 3, 4, 3], [0, 0, 1, 3, 4, 3], [0, 0, 0, 5, 0, 3], [0, 0, 0, 3, 3, 4], [0, 0, 0, 0, 4, 4], [0, 0, 0, 1, 4, 4],
  [0, 0, 0, 3, 5, 0], [0, 0, 0, 3, 5, 1], [0, 0, 0, 2, 2, 5], [0, 0, 1, 2, 2, 5], [0, 0, 2, 2, 5, 2], [0, 0, 0, 4, 2, 4],
  [0, 0, 0, 0, 5, 3], [0, 0, 0, 1, 5, 3], [0, 0, 0, 6, 0, 0], [0, 0, 0, 5, 2, 3], [0, 0, 0, 2, 4, 4], [0, 0, 0, 3, 1, 5],
  [0, 0, 1, 3, 1, 5], [0, 0, 0, 0, 3, 5], [0, 0, 0, 1, 3, 5], [0, 0, 1, 1, 3, 5], [0, 0, 2, 4, 2, 4], [0, 0, 2, 0, 5, 3],
  [0, 0, 0, 2, 5, 3], [0, 0, 1, 2, 5, 3], [0, 0, 2, 5, 2, 3], [0, 0, 0, 6, 2, 0], [0, 0, 0, 6, 0, 2], [0, 0, 0, 0, 6, 0],
  [0, 0, 0, 0, 6, 1], [0, 0, 0, 1, 6, 1], [0, 0, 1, 1, 6, 1], [0, 0, 0, 5, 4, 0], [0, 0, 0, 4, 3, 4], [0, 0, 1, 4, 3, 4],
  [0, 0, 3, 3, 5, 0], [0, 0, 0, 3, 4, 4], [0, 0, 0, 4, 5, 1], [0, 0, 0, 5, 0, 4], [0, 0, 0, 5, 1, 4], [0, 0, 0, 2, 6, 0],
  [0, 0, 0, 2, 6, 1], [0, 0, 0, 0, 6, 2], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 1, 6], [0, 0, 0, 1, 1, 6], [0, 0, 0, 4, 0, 5],
  [0, 0, 0, 4, 1, 5], [0, 0, 0, 0, 5, 4], [0, 0, 0, 1, 5, 4], [0, 0, 0, 4, 5, 2], [0, 0, 0, 3, 3, 5], [0, 0, 0, 0, 4, 5],
  [0, 0, 0, 1, 4, 5], [0, 0, 0, 2, 6, 2], [0, 0, 0, 2, 0, 6], [0, 0, 0, 0, 2, 6], [0, 0, 0, 1, 2, 6], [0, 0, 1, 1, 2, 6],
  [0, 0, 0, 4, 2, 5], [0, 0, 0, 2, 5, 4], [0, 0, 0, 3, 6, 0]
]

private lemma wits_m8_c2_ok : checkPrefixList 8 6 142 wits_m8_c2 = true := by decide

private lemma wits_m8_c2_len : wits_m8_c2.length = 63 := by decide

private def wits_m8_c3 : List (List ℕ) := [
  [0, 0, 0, 3, 6, 1], [0, 0, 0, 6, 3, 2], [0, 0, 0, 2, 4, 5], [0, 0, 0, 6, 2, 3], [0, 0, 1, 6, 2, 3], [0, 0, 0, 0, 6, 3],
  [0, 0, 0, 1, 6, 3], [0, 0, 1, 1, 6, 3], [0, 0, 2, 4, 2, 5], [0, 0, 0, 5, 4, 3], [0, 0, 1, 5, 4, 3], [0, 0, 2, 3, 6, 1],
  [0, 0, 0, 5, 3, 4], [0, 0, 0, 3, 6, 2], [0, 0, 0, 3, 0, 6], [0, 0, 0, 3, 1, 6], [0, 0, 0, 5, 5, 1], [0, 0, 0, 0, 3, 6],
  [0, 0, 0, 1, 3, 6], [0, 0, 0, 3, 5, 4], [0, 0, 0, 4, 3, 5], [0, 0, 0, 6, 4, 0], [0, 0, 0, 6, 4, 1], [0, 0, 0, 3, 4, 5],
  [0, 0, 1, 3, 4, 5], [0, 0, 0, 5, 0, 5], [0, 0, 0, 5, 1, 5], [0, 0, 0, 3, 2, 6], [0, 0, 0, 6, 1, 4], [0, 0, 0, 2, 3, 6],
  [0, 0, 0, 4, 6, 0], [0, 0, 0, 4, 6, 1], [0, 0, 1, 4, 6, 1], [0, 0, 0, 0, 7, 0], [0, 0, 0, 0, 7, 1], [0, 0, 0, 0, 5, 5],
  [0, 0, 0, 1, 5, 5], [0, 0, 1, 1, 5, 5], [0, 0, 0, 3, 6, 3], [0, 0, 0, 7, 2, 2], [0, 0, 0, 6, 2, 4], [0, 0, 1, 6, 2, 4],
  [0, 0, 0, 0, 6, 4], [0, 0, 0, 1, 6, 4], [0, 0, 0, 4, 6, 2], [0, 0, 0, 2, 7, 0], [0, 0, 0, 2, 7, 1], [0, 0, 0, 0, 7, 2],
  [0, 0, 0, 1, 7, 2], [0, 0, 0, 7, 3, 1], [0, 0, 0, 3, 3, 6], [0, 0, 0, 0, 4, 6], [0, 0, 0, 1, 4, 6], [0, 0, 1, 1, 4, 6],
  [0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 1, 7], [0, 0, 0, 1, 1, 7], [0, 0, 1, 1, 1, 7], [0, 0, 0, 4, 2, 6], [0, 0, 0, 2, 7, 2]
]

private lemma wits_m8_c3_ok : checkPrefixList 8 6 205 wits_m8_c3 = true := by decide

private lemma wits_m8_c3_len : wits_m8_c3.length = 60 := by decide

private lemma conjecture2_m8_all (n : ℕ) : Conjecture2At 8 n := by
  by_cases hlow : n ≤ 16
  · exact conjecture2_quadratic 8 n (by decide) (by omega)
  · by_cases hbig : 251412 ≤ n
    · exact conjecture2_m8_large n (by omega)
    · have hcov_0 : ∀ n', 16 ≤ n' → n' ≤ 264 → Conjecture2WindowFree 8 6 8 n' := by
        intro n' h1 h2
        by_cases h_0 : n' ≤ 78
        · exact windowFree_of_checkPrefixList 8 6 16 wits_m8_c0 (by decide) wits_m8_c0_ok n' (by omega) (by rw [wits_m8_c0_len]; omega)
        ·
          by_cases h_1 : n' ≤ 141
          · exact windowFree_of_checkPrefixList 8 6 79 wits_m8_c1 (by decide) wits_m8_c1_ok n' (by omega) (by rw [wits_m8_c1_len]; omega)
          ·
            by_cases h_2 : n' ≤ 204
            · exact windowFree_of_checkPrefixList 8 6 142 wits_m8_c2 (by decide) wits_m8_c2_ok n' (by omega) (by rw [wits_m8_c2_len]; omega)
            ·
              exact windowFree_of_checkPrefixList 8 6 205 wits_m8_c3 (by decide) wits_m8_c3_ok n' (by omega) (by rw [wits_m8_c3_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 8 6 8 16 264 20 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 8 7 8 16 2754 196 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      exact winFree_to_c2 (hcov_2 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m9 : List (List ℕ) := [
  [0, 0, 1, 1, 1, 2], [0, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 2], [2, 2, 0, 0, 0, 0], [2, 0, 2, 0, 0, 0], [0, 2, 2, 0, 0, 0],
  [0, 2, 0, 2, 0, 0], [0, 0, 2, 2, 0, 0], [0, 0, 2, 0, 2, 0], [0, 0, 0, 2, 2, 0], [0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 2, 2],
  [0, 0, 0, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 1, 1, 1, 2, 2], [0, 0, 3, 0, 0, 0], [0, 0, 3, 0, 0, 1], [0, 0, 3, 0, 1, 1],
  [0, 0, 0, 3, 0, 0], [0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 1, 1], [0, 0, 0, 0, 3, 0], [0, 0, 0, 0, 3, 1], [0, 0, 0, 1, 3, 1],
  [0, 0, 0, 0, 0, 3], [0, 0, 0, 0, 1, 3], [0, 0, 0, 1, 1, 3], [0, 0, 1, 1, 1, 3], [0, 0, 3, 2, 0, 0], [0, 0, 3, 0, 2, 0],
  [0, 0, 2, 3, 0, 0], [0, 0, 2, 3, 0, 1], [0, 0, 0, 3, 2, 0], [0, 0, 0, 3, 0, 2], [0, 0, 0, 2, 3, 0], [0, 0, 0, 2, 3, 1],
  [0, 0, 0, 0, 3, 2], [0, 0, 0, 1, 3, 2], [0, 0, 0, 0, 2, 3], [0, 0, 0, 1, 2, 3], [0, 0, 1, 1, 2, 3], [0, 1, 1, 1, 2, 3],
  [0, 0, 3, 2, 2, 0], [0, 0, 3, 2, 0, 2], [0, 0, 2, 3, 2, 0], [0, 0, 2, 3, 0, 2], [0, 0, 2, 2, 3, 0], [0, 0, 0, 3, 2, 2],
  [0, 0, 1, 3, 2, 2]
]

private lemma wits_m9_ok : checkPrefixList 9 6 18 wits_m9 = true := by decide

private lemma wits_m9_len : wits_m9.length = 49 := by decide

private lemma conjecture2_m9_all (n : ℕ) : Conjecture2At 9 n := by
  by_cases hlow : n ≤ 18
  · exact conjecture2_quadratic 9 n (by decide) (by omega)
  · by_cases hbig : 21936 ≤ n
    · exact conjecture2_m9_large n (by omega)
    · have hcov_0 : ∀ n', 18 ≤ n' → n' ≤ 66 → Conjecture2WindowFree 9 6 9 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 9 6 18 wits_m9 (by decide) wits_m9_ok
            n' h1 (by rw [wits_m9_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 9 6 9 18 66 4 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 9 7 9 18 154 10 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 9 8 9 18 839 52 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      exact winFree_to_c2 (hcov_3 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m10 : List (List ℕ) := [
  [0, 0, 0, 1, 1, 1, 2], [0, 0, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 2], [2, 0, 2, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 2, 2, 0, 0], [0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 2, 2, 0],
  [0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 1, 2, 2], [0, 0, 3, 0, 0, 0, 1],
  [0, 0, 3, 0, 0, 1, 1], [0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 3, 0, 0, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 0, 3, 0, 1],
  [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 0, 0, 3, 0], [0, 0, 0, 0, 0, 3, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0, 1, 3],
  [0, 0, 0, 0, 1, 1, 3], [0, 0, 0, 1, 1, 1, 3], [0, 0, 1, 1, 1, 1, 3], [0, 0, 2, 3, 0, 0, 1], [0, 0, 0, 3, 2, 0, 0], [0, 0, 0, 3, 0, 2, 0],
  [0, 0, 0, 2, 3, 0, 0], [0, 0, 0, 2, 3, 0, 1], [0, 0, 0, 0, 3, 2, 0], [0, 0, 0, 0, 3, 0, 2], [0, 0, 0, 0, 2, 3, 0], [0, 0, 0, 0, 2, 3, 1],
  [0, 0, 0, 0, 0, 3, 2], [0, 0, 0, 0, 1, 3, 2], [0, 0, 0, 0, 0, 2, 3], [0, 0, 0, 0, 1, 2, 3], [0, 0, 0, 1, 1, 2, 3], [0, 0, 1, 1, 1, 2, 3],
  [0, 0, 2, 3, 0, 2, 0], [0, 0, 2, 2, 3, 0, 0], [0, 0, 0, 3, 2, 2, 0], [0, 0, 0, 3, 2, 0, 2], [0, 0, 0, 2, 3, 2, 0], [0, 0, 0, 2, 3, 0, 2],
  [0, 0, 0, 2, 2, 3, 0], [0, 0, 0, 0, 3, 2, 2], [0, 0, 0, 1, 3, 2, 2], [0, 0, 0, 0, 2, 3, 2], [0, 0, 0, 1, 2, 3, 2], [0, 0, 0, 0, 2, 2, 3],
  [0, 0, 0, 1, 2, 2, 3], [0, 0, 0, 3, 3, 0, 0], [0, 0, 0, 0, 4, 0, 0], [0, 0, 0, 0, 4, 0, 1], [0, 0, 0, 0, 4, 1, 1], [0, 0, 0, 1, 4, 1, 1]
]

private lemma wits_m10_ok : checkPrefixList 10 7 20 wits_m10 = true := by decide

private lemma wits_m10_len : wits_m10.length = 66 := by decide

private lemma conjecture2_m10_all (n : ℕ) : Conjecture2At 10 n := by
  by_cases hlow : n ≤ 20
  · exact conjecture2_quadratic 10 n (by decide) (by omega)
  · by_cases hbig : 70362 ≤ n
    · exact conjecture2_m10_large n (by omega)
    · have hcov_0 : ∀ n', 20 ≤ n' → n' ≤ 85 → Conjecture2WindowFree 10 7 10 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 10 7 20 wits_m10 (by decide) wits_m10_ok
            n' h1 (by rw [wits_m10_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 10 7 10 20 85 5 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 10 8 10 20 250 14 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 10 9 10 20 1811 100 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      exact winFree_to_c2 (hcov_3 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m11 : List (List ℕ) := [
  [0, 0, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 2], [2, 2, 0, 0, 0, 0, 0], [2, 0, 2, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 2, 2, 0, 0], [0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 2, 2, 0],
  [0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 1, 2, 2], [0, 0, 3, 0, 0, 0, 0],
  [0, 0, 3, 0, 0, 0, 1], [0, 0, 3, 0, 0, 1, 1], [0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 3, 0, 0, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 0, 3, 0, 0],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 0, 0, 3, 0], [0, 0, 0, 0, 0, 3, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 0, 0, 0, 3],
  [0, 0, 0, 0, 0, 1, 3], [0, 0, 0, 0, 1, 1, 3], [0, 0, 0, 1, 1, 1, 3], [0, 0, 1, 1, 1, 1, 3], [0, 0, 2, 3, 0, 0, 0], [0, 0, 2, 3, 0, 0, 1]
]

private lemma wits_m11_ok : checkPrefixList 11 7 22 wits_m11 = true := by decide

private lemma wits_m11_len : wits_m11.length = 36 := by decide

private lemma conjecture2_m11_all (n : ℕ) : Conjecture2At 11 n := by
  by_cases hlow : n ≤ 22
  · exact conjecture2_quadratic 11 n (by decide) (by omega)
  · by_cases hbig : 49050 ≤ n
    · exact conjecture2_m11_large n (by omega)
    · have hcov_0 : ∀ n', 22 ≤ n' → n' ≤ 57 → Conjecture2WindowFree 11 7 11 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 11 7 22 wits_m11 (by decide) wits_m11_ok
            n' h1 (by rw [wits_m11_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 11 7 11 22 57 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 11 8 11 22 111 5 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 11 9 11 22 296 15 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 11 10 11 22 2306 115 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      exact winFree_to_c2 (hcov_4 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m12 : List (List ℕ) := [
  [0, 0, 0, 1, 1, 1, 1, 2], [0, 0, 1, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 2], [2, 0, 2, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0],
  [0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 0, 1, 1, 2, 2],
  [0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 2, 2], [0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 1], [0, 0, 0, 3, 0, 0, 1, 1],
  [0, 0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 0, 3, 0, 0, 1], [0, 0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 0, 0, 3, 1, 1],
  [0, 0, 0, 0, 0, 0, 3, 0], [0, 0, 0, 0, 0, 0, 3, 1], [0, 0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0, 0, 1, 3], [0, 0, 0, 0, 0, 1, 1, 3],
  [0, 0, 0, 0, 1, 1, 1, 3], [0, 0, 0, 1, 1, 1, 1, 3], [0, 0, 0, 3, 2, 0, 0, 0], [0, 0, 0, 3, 0, 2, 0, 0]
]

private lemma wits_m12_ok : checkPrefixList 12 8 24 wits_m12 = true := by decide

private lemma wits_m12_len : wits_m12.length = 40 := by decide

private lemma conjecture2_m12_all (n : ℕ) : Conjecture2At 12 n := by
  by_cases hlow : n ≤ 24
  · exact conjecture2_quadratic 12 n (by decide) (by omega)
  · by_cases hbig : 12705 ≤ n
    · exact conjecture2_m12_large n (by omega)
    · have hcov_0 : ∀ n', 24 ≤ n' → n' ≤ 63 → Conjecture2WindowFree 12 8 12 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 12 8 24 wits_m12 (by decide) wits_m12_ok
            n' h1 (by rw [wits_m12_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 12 8 12 24 63 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 12 9 12 24 123 5 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 12 10 12 24 328 15 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 12 11 12 24 2548 115 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      exact winFree_to_c2 (hcov_4 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m13 : List (List ℕ) := [
  [0, 0, 1, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 2], [2, 2, 0, 0, 0, 0, 0, 0], [2, 0, 2, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0],
  [0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 0, 1, 1, 2, 2],
  [0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 2, 2], [0, 0, 3, 0, 0, 0, 0, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 1],
  [0, 0, 0, 3, 0, 0, 1, 1], [0, 0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 0, 3, 0, 0, 1]
]

private lemma wits_m13_ok : checkPrefixList 13 8 26 wits_m13 = true := by decide

private lemma wits_m13_len : wits_m13.length = 27 := by decide

private lemma conjecture2_m13_all (n : ℕ) : Conjecture2At 13 n := by
  by_cases hlow : n ≤ 26
  · exact conjecture2_quadratic 13 n (by decide) (by omega)
  · by_cases hbig : 23400 ≤ n
    · exact conjecture2_large_ge_13 13 n (by decide) (by omega)
    · have hcov_0 : ∀ n', 26 ≤ n' → n' ≤ 52 → Conjecture2WindowFree 13 8 13 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 13 8 26 wits_m13 (by decide) wits_m13_ok
            n' h1 (by rw [wits_m13_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 13 8 13 26 52 2 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 13 9 13 26 74 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 13 10 13 26 140 6 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 13 11 13 26 476 20 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      have hcov_5 := conjecture2_buffer_extend 13 12 13 26 4866 202 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_4
      exact winFree_to_c2 (hcov_5 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m14 : List (List ℕ) := [
  [0, 0, 0, 1, 1, 1, 1, 1, 2], [0, 0, 1, 1, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 2], [2, 0, 2, 0, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 2, 2],
  [0, 0, 0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 0, 0, 1, 1, 2, 2], [0, 0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 0, 1, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 1, 2, 2], [0, 0, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 3, 0, 0, 0, 0, 1], [0, 0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 0, 3, 0, 0, 0, 1], [0, 0, 0, 0, 3, 0, 0, 1, 1]
]

private lemma wits_m14_ok : checkPrefixList 14 9 28 wits_m14 = true := by decide

private lemma wits_m14_len : wits_m14.length = 29 := by decide

private lemma conjecture2_m14_all (n : ℕ) : Conjecture2At 14 n := by
  by_cases hlow : n ≤ 28
  · exact conjecture2_quadratic 14 n (by decide) (by omega)
  · by_cases hbig : 25350 ≤ n
    · exact conjecture2_large_ge_13 14 n (by decide) (by omega)
    · have hcov_0 : ∀ n', 28 ≤ n' → n' ≤ 56 → Conjecture2WindowFree 14 9 14 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 14 9 28 wits_m14 (by decide) wits_m14_ok
            n' h1 (by rw [wits_m14_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 14 9 14 28 56 2 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 14 10 14 28 80 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 14 11 14 28 152 6 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 14 12 14 28 518 20 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      have hcov_5 := conjecture2_buffer_extend 14 13 14 28 5288 203 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_4
      exact winFree_to_c2 (hcov_5 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m15 : List (List ℕ) := [
  [0, 0, 1, 1, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 2], [2, 2, 0, 0, 0, 0, 0, 0, 0], [2, 0, 2, 0, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 2, 2],
  [0, 0, 0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 0, 0, 1, 1, 2, 2], [0, 0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 0, 1, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 1, 2, 2], [0, 0, 3, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 0, 1], [0, 0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 0, 3, 0, 0, 0, 1], [0, 0, 0, 0, 3, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 3, 0, 0, 0]
]

private lemma wits_m15_ok : checkPrefixList 15 9 30 wits_m15 = true := by decide

private lemma wits_m15_len : wits_m15.length = 31 := by decide

private lemma conjecture2_m15_all (n : ℕ) : Conjecture2At 15 n := by
  by_cases hlow : n ≤ 30
  · exact conjecture2_quadratic 15 n (by decide) (by omega)
  · by_cases hbig : 27300 ≤ n
    · exact conjecture2_large_ge_13 15 n (by decide) (by omega)
    · have hcov_0 : ∀ n', 30 ≤ n' → n' ≤ 60 → Conjecture2WindowFree 15 9 15 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 15 9 30 wits_m15 (by decide) wits_m15_ok
            n' h1 (by rw [wits_m15_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 15 9 15 30 60 2 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 15 10 15 30 85 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 15 11 15 30 160 6 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 15 12 15 30 541 20 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      have hcov_5 := conjecture2_buffer_extend 15 13 15 30 5501 203 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_4
      exact winFree_to_c2 (hcov_5 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m16 : List (List ℕ) := [
  [0, 0, 0, 1, 1, 1, 1, 1, 1, 2], [0, 0, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [2, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 0, 0, 0, 1, 1, 2, 2], [0, 0, 0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 0, 0, 1, 1, 1, 1, 2, 2],
  [0, 0, 0, 1, 1, 1, 1, 1, 2, 2], [0, 0, 0, 3, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 0, 0, 1], [0, 0, 0, 3, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 0, 0, 0, 3, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 0, 0, 3, 0, 0, 0, 1]
]

private lemma wits_m16_ok : checkPrefixList 16 10 32 wits_m16 = true := by decide

private lemma wits_m16_len : wits_m16.length = 33 := by decide

private lemma conjecture2_m16_all (n : ℕ) : Conjecture2At 16 n := by
  by_cases hlow : n ≤ 32
  · exact conjecture2_quadratic 16 n (by decide) (by omega)
  · by_cases hbig : 29250 ≤ n
    · exact conjecture2_large_ge_13 16 n (by decide) (by omega)
    · have hcov_0 : ∀ n', 32 ≤ n' → n' ≤ 64 → Conjecture2WindowFree 16 10 16 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 16 10 32 wits_m16 (by decide) wits_m16_ok
            n' h1 (by rw [wits_m16_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 16 10 16 32 64 2 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 16 11 16 32 91 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 16 12 16 32 172 6 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 16 13 16 32 583 20 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      have hcov_5 := conjecture2_buffer_extend 16 14 16 32 5923 204 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_4
      exact winFree_to_c2 (hcov_5 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m17 : List (List ℕ) := [
  [0, 0, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 0, 0, 0, 1, 1, 2, 2], [0, 0, 0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 0, 0, 1, 1, 1, 1, 2, 2],
  [0, 0, 0, 1, 1, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 1, 1, 2, 2], [0, 0, 0, 3, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 0, 0, 1], [0, 0, 0, 3, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 3, 0, 0, 0, 0, 1], [0, 0, 0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 0, 0, 3, 0, 0, 0, 1], [0, 0, 0, 0, 0, 3, 0, 0, 1, 1]
]

private lemma wits_m17_ok : checkPrefixList 17 10 34 wits_m17 = true := by decide

private lemma wits_m17_len : wits_m17.length = 35 := by decide

private lemma conjecture2_m17_all (n : ℕ) : Conjecture2At 17 n := by
  by_cases hlow : n ≤ 34
  · exact conjecture2_quadratic 17 n (by decide) (by omega)
  · by_cases hbig : 31200 ≤ n
    · exact conjecture2_large_ge_13 17 n (by decide) (by omega)
    · have hcov_0 : ∀ n', 34 ≤ n' → n' ≤ 68 → Conjecture2WindowFree 17 10 17 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 17 10 34 wits_m17 (by decide) wits_m17_ok
            n' h1 (by rw [wits_m17_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 17 10 17 34 68 2 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 17 11 17 34 96 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 17 12 17 34 180 6 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 17 13 17 34 606 20 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      have hcov_5 := conjecture2_buffer_extend 17 14 17 34 6136 204 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_4
      exact winFree_to_c2 (hcov_5 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m18 : List (List ℕ) := [
  [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2], [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2], [0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2], [0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2], [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]
]

private lemma wits_m18_ok : checkPrefixList 18 11 36 wits_m18 = true := by decide

private lemma wits_m18_len : wits_m18.length = 37 := by decide

private lemma conjecture2_m18_all (n : ℕ) : Conjecture2At 18 n := by
  by_cases hlow : n ≤ 36
  · exact conjecture2_quadratic 18 n (by decide) (by omega)
  · by_cases hbig : 33150 ≤ n
    · exact conjecture2_large_ge_13 18 n (by decide) (by omega)
    · have hcov_0 : ∀ n', 36 ≤ n' → n' ≤ 72 → Conjecture2WindowFree 18 11 18 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 18 11 36 wits_m18 (by decide) wits_m18_ok
            n' h1 (by rw [wits_m18_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 18 11 18 36 72 2 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 18 12 18 36 102 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 18 13 18 36 192 6 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 18 14 18 36 648 20 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      have hcov_5 := conjecture2_buffer_extend 18 15 18 36 6558 204 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_4
      exact winFree_to_c2 (hcov_5 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))

private def wits_m19 : List (List ℕ) := [
  [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2], [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2], [0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2], [0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2], [0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2], [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1]
]

private lemma wits_m19_ok : checkPrefixList 19 11 38 wits_m19 = true := by decide

private lemma wits_m19_len : wits_m19.length = 39 := by decide

private lemma conjecture2_m19_all (n : ℕ) : Conjecture2At 19 n := by
  by_cases hlow : n ≤ 38
  · exact conjecture2_quadratic 19 n (by decide) (by omega)
  · by_cases hbig : 35100 ≤ n
    · exact conjecture2_large_ge_13 19 n (by decide) (by omega)
    · have hcov_0 : ∀ n', 38 ≤ n' → n' ≤ 76 → Conjecture2WindowFree 19 11 19 n' :=
        fun n' h1 h2 =>
          windowFree_of_checkPrefixList 19 11 38 wits_m19 (by decide) wits_m19_ok
            n' h1 (by rw [wits_m19_len]; omega)
      have hcov_1 := conjecture2_buffer_extend 19 11 19 38 76 2 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_0
      have hcov_2 := conjecture2_buffer_extend 19 12 19 38 107 3 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_1
      have hcov_3 := conjecture2_buffer_extend 19 13 19 38 200 6 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_2
      have hcov_4 := conjecture2_buffer_extend 19 14 19 38 671 20 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_3
      have hcov_5 := conjecture2_buffer_extend 19 15 19 38 6771 205 (by decide) (by omega) (by decide) (by decide) (by decide) hcov_4
      exact winFree_to_c2 (hcov_5 n (by omega) (le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (by decide)))


/-! ### Part 6: Headline Theorems (`m ≥ 8` and `m = 5 ∨ m ≥ 8`) -/

/-- **Complete Resolution of Sun's Conjecture 2 for All `m ≥ 8` and All `n : ℕ`**:
Zero exceptions across every order `m ≥ 8` and every natural number `n : ℕ`. -/
theorem conjecture2_all_m_ge_8 (m n : ℕ) (hm : 8 ≤ m) : Conjecture2At m n := by
  by_cases h20 : 20 ≤ m
  · exact conjecture2_all_m_ge_20 m n h20
  · have hcases : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨
        m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact conjecture2_m8_all n
    · exact conjecture2_m9_all n
    · exact conjecture2_m10_all n
    · exact conjecture2_m11_all n
    · exact conjecture2_m12_all n
    · exact conjecture2_m13_all n
    · exact conjecture2_m14_all n
    · exact conjecture2_m15_all n
    · exact conjecture2_m16_all n
    · exact conjecture2_m17_all n
    · exact conjecture2_m18_all n
    · exact conjecture2_m19_all n

/-- **Combined Resolution of Sun's Conjecture 2 for `m = 5` and All `m ≥ 8`**:
Reduces Zhi-Wei Sun's unrestricted Conjecture 2 (`∀ m > 2, ∀ n : ℕ`) to just the
four small orders `m ∈ {3, 4, 6, 7}`. -/
theorem conjecture2_m5_and_all_ge_8 (m n : ℕ) (hm : m = 5 ∨ 8 ≤ m) : Conjecture2At m n := by
  rcases hm with rfl | h8
  · exact conjecture2_m5_all_nat n
  · exact conjecture2_all_m_ge_8 m n h8

end OeisA160324
