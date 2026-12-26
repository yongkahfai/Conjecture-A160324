module

public import FormalConjectures.OEIS.«160324»
public import OeisA160324_Target1
public import GaussEureka

/-!
# OEIS A160324 Conjecture 4 & Conjecture 2 — Complete Quadratic Regime (`n ≤ m * (m + 1)`)

Using the formally verified **Gauss's Eureka Theorem** (`GaussEureka.gauss_eureka`),
we prove unconditionally (zero gaps, zero `native_decide`, standard axioms only):

- `OeisA160324.conjecture4_quadratic`: for all `m > 2` and all `n ≤ m * (m + 1)`,
  `∃ x1 x2 x3 r, r ≤ m - 3 ∧ n = p_{m+1}(x1) + p_{m+2}(x2) + p_{m+3}(x3) + r`.
- `OeisA160324.conjecture2_quadratic`: for all `m > 2` and all `n ≤ m * (m + 1)`,
  `∃ x : Fin m → ℕ, n = ∑ i : Fin m, p_{m + i + 1}(x i)`.
-/

@[expose] public section

namespace OeisA160324

/- Part 1: Canonical Eureka triples (`a ≥ b ≥ c`, no `1`s) -/

/-- Canonical ordering of a triangular triple: `a ≥ b ≥ c` with `1` normalized to `0`. -/
def Canonical (a b c : ℕ) : Prop :=
  b ≤ a ∧ c ≤ b ∧ a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1

lemma tri_zero : tri 0 = 0 := rfl
lemma tri_one : tri 1 = 0 := rfl
lemma tri_two : tri 2 = 1 := rfl
lemma tri_three : tri 3 = 3 := rfl

private lemma tri_mono {x y : ℕ} (h : x ≤ y) : tri x ≤ tri y := by
  have h1 := two_mul_tri x
  have h2 := two_mul_tri y
  have h3 : x * (x - 1) ≤ y * (y - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

private lemma tri_succ (x : ℕ) : tri (x + 1) = tri x + x := by
  have h1 := two_mul_tri (x + 1)
  have h2 := two_mul_tri x
  cases x with
  | zero => simp [tri]
  | succ k =>
    have h1' : 2 * tri (k + 1 + 1) = (k + 1 + 1) * (k + 1) := by simpa using h1
    have h2' : 2 * tri (k + 1) = (k + 1) * k := by simpa using h2
    have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    omega

/-- **Canonical Gauss Eureka Theorem**: every `Q : ℕ` is `tri a + tri b + tri c`
with `a ≥ b ≥ c` and `a, b, c ≠ 1`. -/
theorem gauss_eureka_canonical (Q : ℕ) :
    ∃ a b c : ℕ, Canonical a b c ∧ Q = tri a + tri b + tri c := by
  obtain ⟨x, y, z, hQ⟩ := GaussEureka.gauss_eureka Q
  let norm1 (k : ℕ) : ℕ := if k = 1 then 0 else k
  have htri_norm : ∀ k : ℕ, tri (norm1 k) = k * (k - 1) / 2 := by
    intro k; by_cases hk : k = 1 <;> simp [norm1, hk, tri]
  have hne1 : ∀ k : ℕ, norm1 k ≠ 1 := by
    intro k; by_cases hk : k = 1 <;> simp [norm1, hk]
  let u := norm1 x; let v := norm1 y; let w := norm1 z
  have hsum : Q = tri u + tri v + tri w := by
    rw [htri_norm x, htri_norm y, htri_norm z]; exact hQ
  have hu : u ≠ 1 := hne1 x
  have hv : v ≠ 1 := hne1 y
  have hw : w ≠ 1 := hne1 z
  by_cases huv : v ≤ u
  · by_cases hvw : w ≤ v
    · exact ⟨u, v, w, ⟨huv, hvw, hu, hv, hw⟩, hsum⟩
    · by_cases huw : w ≤ u
      · exact ⟨u, w, v, ⟨huw, le_of_not_ge hvw, hu, hw, hv⟩, by omega⟩
      · exact ⟨w, u, v, ⟨le_of_not_ge huw, huv, hw, hu, hv⟩, by omega⟩
  · by_cases huw : w ≤ u
    · exact ⟨v, u, w, ⟨le_of_not_ge huv, huw, hv, hu, hw⟩, by omega⟩
    · by_cases hvw : w ≤ v
      · exact ⟨v, w, u, ⟨hvw, le_of_not_ge huw, hv, hw, hu⟩, by omega⟩
      · exact ⟨w, v, u, ⟨le_of_not_ge hvw, le_of_not_ge huv, hw, hv, hu⟩, by omega⟩

/- Part 2: Base shifts, `0 ↔ 1` flips, and interval stitching -/

/-- Number of zeros in a triple `(a, b, c)`. -/
def zCount (a b c : ℕ) : ℕ :=
  (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0)

/-- Minimum base value `p_{m+1}(x1) + p_{m+2}(x2) + p_{m+3}(x3)` for `(a ≥ b ≥ c)`. -/
def Bmin (m a b c : ℕ) : ℕ :=
  (m - 1) * (tri a + tri b + tri c) + (tri b + 2 * tri c) + (a + b + c)

/-- Maximum base value (including all `0 ↔ 1` flips) for `(a ≥ b ≥ c)`. -/
def Bmax (m a b c : ℕ) : ℕ :=
  (m - 1) * (tri a + tri b + tri c) + (tri b + 2 * tri a) + (a + b + c) + zCount a b c

/-- Every valid triple `(x1, x2, x3)` covers `[v, v + m - 3]`. -/
lemma covers_window (m x1 x2 x3 n : ℕ)
    (hlo : polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 ≤ n)
    (hhi : n ≤ polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + (m - 3)) :
    Conjecture4At m n :=
  ⟨x1, x2, x3, n - (polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3),
    by omega, by omega⟩

/-- Direct triangular-coordinate window coverage helper. -/
private lemma covers_tri_window (m x1 x2 x3 v n : ℕ) (hm : 1 ≤ m)
    (hv : (m - 1) * (tri x1 + tri x2 + tri x3) + (tri x2 + 2 * tri x3) + (x1 + x2 + x3) = v)
    (hlo : v ≤ n) (hhi : n ≤ v + (m - 3)) :
    Conjecture4At m n := by
  have heq : polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 = v := by
    rw [three_polygonal_decomp m x1 x2 x3 hm, hv]
  exact covers_window m x1 x2 x3 n (by rw [heq]; exact hlo) (by rw [heq]; exact hhi)

/-- Stitching helper for overlapping remainder windows. -/
lemma stitch_intervals {m lo mid1 mid2 hi : ℕ}
    (h1 : ∀ n, lo ≤ n → n ≤ mid1 + (m - 3) → Conjecture4At m n)
    (h2 : ∀ n, mid2 ≤ n → n ≤ hi + (m - 3) → Conjecture4At m n)
    (hstep : mid2 ≤ mid1 + (m - 2)) (hm : 3 ≤ m) :
    ∀ n, lo ≤ n → n ≤ hi + (m - 3) → Conjecture4At m n := by
  intro n hlo hhi
  by_cases hn : n ≤ mid1 + (m - 3)
  · exact h1 n hlo hn
  · exact h2 n (by omega) hhi

/-- Flipping `zCount` zeros to `1`s on `(c, b, a)` shifts the base value by `0, 1, ..., zCount`. -/
private lemma perm_with_zero_flips_covers (m c b a : ℕ) (hm : 3 ≤ m) :
    ∀ n,
      (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a) ≤ n →
      n ≤ (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a) + zCount a b c + (m - 3) →
      Conjecture4At m n := by
  let base := (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a)
  let bump (k : ℕ) : ℕ := if k = 0 then 1 else k
  have htri_bump : ∀ k : ℕ, tri (bump k) = tri k := by
    intro k; by_cases hk : k = 0 <;> simp [bump, hk, tri]
  have hval_bump : ∀ k : ℕ, bump k = k + (if k = 0 then 1 else 0) := by
    intro k; by_cases hk : k = 0 <;> simp [bump, hk]
  have h0 : ∀ n, base ≤ n → n ≤ base + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window m c b a base n (by omega) rfl hlo hhi
  have h1 : ∀ n, base + (if c = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window m (bump c) b a (base + (if c = 0 then 1 else 0)) n (by omega)
      (by have hc := htri_bump c; have hvc := hval_bump c; rw [hc, hvc]; dsimp only [base]; omega) hlo hhi
  have h2 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window m (bump c) (bump b) a
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0)) n (by omega)
      (by have hc := htri_bump c; have hb := htri_bump b
          have hvc := hval_bump c; have hvb := hval_bump b
          rw [hc, hb, hvc, hvb]; dsimp only [base]; omega) hlo hhi
  have h3 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) + (m - 3) →
      Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window m (bump c) (bump b) (bump a)
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0)) n (by omega)
      (by have hc := htri_bump c; have hb := htri_bump b; have ha := htri_bump a
          have hvc := hval_bump c; have hvb := hval_bump b; have hva := hval_bump a
          rw [hc, hb, ha, hvc, hvb, hva]; dsimp only [base]; omega) hlo hhi
  have h01 := stitch_intervals h0 h1 (by split_ifs <;> omega) hm
  have h02 := stitch_intervals h01 h2 (by split_ifs <;> omega) hm
  have h03 := stitch_intervals h02 h3 (by split_ifs <;> omega) hm
  intro n hlo hhi
  have hzc : zCount a b c =
      (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) := by
    unfold zCount; omega
  exact h03 n hlo (by omega)

/-- **4-permutation covering lemma**: whenever `tri a - tri c ≤ m - 2`, a canonical triple
`(a ≥ b ≥ c)` covers the entire interval `[Bmin m a b c, Bmax m a b c + (m - 3)]`. -/
theorem canonical_covers_of_spread_le (m a b c : ℕ) (hm : 3 ≤ m)
    (hcan : Canonical a b c) (hspread : tri a - tri c ≤ m - 2) :
    ∀ n, Bmin m a b c ≤ n → n ≤ Bmax m a b c + (m - 3) → Conjecture4At m n := by
  have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono hcan.2.1, tri_mono hcan.1⟩
  let Q := tri a + tri b + tri c
  let S := a + b + c
  have h_abc : ∀ n, (m - 1) * Q + (tri b + 2 * tri c) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri c) + S + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window m a b c _ n (by omega) rfl hlo hhi
  have h_acb : ∀ n, (m - 1) * Q + (tri c + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri c + 2 * tri b) + S + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window m a c b _ n (by omega) (by
      have h1 : tri a + tri c + tri b = Q := by omega
      have h2 : a + c + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cab : ∀ n, (m - 1) * Q + (tri a + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri a + 2 * tri b) + S + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window m c a b _ n (by omega) (by
      have h1 : tri c + tri a + tri b = Q := by omega
      have h2 : c + a + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cba : ∀ n, (m - 1) * Q + (tri b + 2 * tri a) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri a) + S + zCount a b c + (m - 3) → Conjecture4At m n := by
    intro n hlo hhi
    have h1 : tri c + tri b + tri a = Q := by omega
    have h2 : c + b + a = S := by omega
    exact perm_with_zero_flips_covers m c b a hm n (by rw [h1, h2]; exact hlo) (by rw [h1, h2]; exact hhi)
  have h_12 := stitch_intervals h_abc h_acb (by omega) hm
  have h_123 := stitch_intervals h_12 h_cab (by omega) hm
  have h_1234 := stitch_intervals h_123 h_cba (by omega) hm
  intro n hlo hhi
  exact h_1234 n (by simpa [Bmin, Q, S] using hlo) (by simpa [Bmax, Q, S] using hhi)

/-- **Full single-`Q` covering lemma up to `m * (m + 1)`** for `m ≥ 4`, `Q ≤ m + 1`, and ANY
canonical triple `(a, b, c)` summing to `Q`. -/
theorem canonical_covers_upto_quad (m a b c : ℕ) (hm : 4 ≤ m)
    (hcan : Canonical a b c) (hQ_le : tri a + tri b + tri c ≤ m + 1) :
    ∀ n, Bmin m a b c ≤ n → n ≤ min (Bmax m a b c + (m - 3)) (m * (m + 1)) → Conjecture4At m n := by
  by_cases hspread : tri a - tri c ≤ m - 2
  · intro n hlo hhi
    exact canonical_covers_of_spread_le m a b c (by omega) hcan hspread n hlo (le_trans hhi (min_le_left _ _))
  · have htb_tc : tri b + tri c ≤ 2 := by omega
    have hcb : tri c ≤ tri b := tri_mono hcan.2.1
    have htri_cases : ∀ x : ℕ, x ≠ 1 → tri x ≤ 2 → x = 0 ∨ x = 2 := by
      intro x hx htx
      have hx2 := two_mul_tri x
      by_cases h0 : x = 0
      · exact Or.inl h0
      · by_cases h2 : x = 2
        · exact Or.inr h2
        · have hx3 : 3 ≤ x := by omega
          have : 6 ≤ x * (x - 1) := Nat.mul_le_mul hx3 (show 2 ≤ x - 1 by omega)
          omega
    have hb_case : b = 0 ∨ b = 2 := htri_cases b hcan.2.2.2.1 (by omega)
    have hc_case : c = 0 ∨ c = 2 := htri_cases c hcan.2.2.2.2 (by omega)
    rcases hb_case with rfl | rfl <;> rcases hc_case with rfl | rfl
    · -- Subcase b = 0, c = 0: tri a ∈ {m - 1, m, m + 1}
      have hta_lo : m - 1 ≤ tri a := by simp only [tri_zero] at hspread ⊢; omega
      have hta_hi : tri a ≤ m + 1 := by simp only [tri_zero] at hQ_le ⊢; omega
      have ha_ge2 : 2 ≤ a := by
        have := two_mul_tri a
        have : 3 ≤ tri a := by omega
        by_contra hlt; push Not at hlt
        have : a ≤ 1 := by omega
        interval_cases a <;> omega
      let Q := tri a
      have h00 : ∀ n, (m - 1) * Q + a ≤ n → n ≤ (m - 1) * Q + a + (m - 3) → Conjecture4At m n :=
        fun n h1 h2 => covers_tri_window m a 0 0 _ n (by omega) (by simp [Q, tri_zero]) h1 h2
      have h10 : ∀ n, (m - 1) * Q + a + 1 ≤ n → n ≤ (m - 1) * Q + a + 1 + (m - 3) → Conjecture4At m n :=
        fun n h1 h2 => covers_tri_window m a 1 0 _ n (by omega) (by simp [Q, tri_zero, tri_one]; omega) h1 h2
      have h11 : ∀ n, (m - 1) * Q + a + 2 ≤ n → n ≤ (m - 1) * Q + a + 2 + (m - 3) → Conjecture4At m n :=
        fun n h1 h2 => covers_tri_window m a 1 1 _ n (by omega) (by simp [Q, tri_one]; omega) h1 h2
      have h_first := stitch_intervals (stitch_intervals h00 h10 (by omega) (by omega)) h11 (by omega) (by omega)
      by_cases hQ_eq : tri a = m + 1
      · intro n hlo hhi
        apply h_first n
        · have : Bmin m a 0 0 = (m - 1) * Q + a := by simp [Bmin, Q, tri_zero]
          omega
        · have hbound : m * (m + 1) ≤ (m - 1) * Q + a + 2 + (m - 3) := by
            have hmul : (m - 1) * Q + (m + 1) = m * (m + 1) := by
              rw [show Q = m + 1 from hQ_eq]
              have hm1 : m - 1 + 1 = m := by omega
              calc (m - 1) * (m + 1) + (m + 1) = (m - 1 + 1) * (m + 1) := by ring
                _ = m * (m + 1) := by rw [hm1]
            omega
          exact le_trans (le_trans hhi (min_le_right _ _)) hbound
      · have hta_le_m : Q ≤ m := by omega
        have h0a0 : ∀ n, (m - 1) * Q + a + Q ≤ n → n ≤ (m - 1) * Q + a + Q + (m - 3) → Conjecture4At m n :=
          fun n h1 h2 => covers_tri_window m 0 a 0 _ n (by omega) (by simp [Q, tri_zero]; omega) h1 h2
        have h1a0 : ∀ n, (m - 1) * Q + a + Q + 1 ≤ n → n ≤ (m - 1) * Q + a + Q + 1 + (m - 3) → Conjecture4At m n :=
          fun n h1 h2 => covers_tri_window m 1 a 0 _ n (by omega) (by simp [Q, tri_zero, tri_one]; omega) h1 h2
        have h1a1 : ∀ n, (m - 1) * Q + a + Q + 2 ≤ n → n ≤ (m - 1) * Q + a + Q + 2 + (m - 3) → Conjecture4At m n :=
          fun n h1 h2 => covers_tri_window m 1 a 1 _ n (by omega) (by simp [Q, tri_one]; omega) h1 h2
        have h00a : ∀ n, (m - 1) * Q + a + 2 * Q ≤ n → n ≤ (m - 1) * Q + a + 2 * Q + (m - 3) → Conjecture4At m n :=
          fun n h1 h2 => covers_tri_window m 0 0 a _ n (by omega) (by simp [Q, tri_zero]; omega) h1 h2
        have h10a : ∀ n, (m - 1) * Q + a + 2 * Q + 1 ≤ n → n ≤ (m - 1) * Q + a + 2 * Q + 1 + (m - 3) → Conjecture4At m n :=
          fun n h1 h2 => covers_tri_window m 1 0 a _ n (by omega) (by simp [Q, tri_zero, tri_one]; omega) h1 h2
        have h11a : ∀ n, (m - 1) * Q + a + 2 * Q + 2 ≤ n → n ≤ (m - 1) * Q + a + 2 * Q + 2 + (m - 3) → Conjecture4At m n :=
          fun n h1 h2 => covers_tri_window m 1 1 a _ n (by omega) (by simp [Q, tri_one]; omega) h1 h2
        have h_mid := stitch_intervals (stitch_intervals h0a0 h1a0 (by omega) (by omega)) h1a1 (by omega) (by omega)
        have h_last := stitch_intervals (stitch_intervals h00a h10a (by omega) (by omega)) h11a (by omega) (by omega)
        have h_all := stitch_intervals (stitch_intervals h_first h_mid (by omega) (by omega)) h_last (by omega) (by omega)
        intro n hlo hhi
        have ha_ne0 : a ≠ 0 := by omega
        have hBmin : Bmin m a 0 0 = (m - 1) * Q + a := by simp [Bmin, Q, tri_zero]
        have hBmax : Bmax m a 0 0 = (m - 1) * Q + a + 2 * Q + 2 := by
          simp [Bmax, Q, zCount, tri_zero, ha_ne0]; omega
        exact h_all n (by omega) (by have := le_trans hhi (min_le_left _ _); omega)
    · have := hcan.2.1; omega
    · -- Subcase b = 2, c = 0: tri a ∈ {m - 1, m}
      have hta_lo : m - 1 ≤ tri a := by simp only [tri_zero] at hspread ⊢; omega
      have hta_hi : tri a ≤ m := by simp only [tri_zero, tri_two] at hQ_le ⊢; omega
      have ha_ne0 : a ≠ 0 := by
        intro h0; subst h0; simp [tri_zero] at hta_lo; omega
      let Q := tri a + 1
      let base0 := (m - 1) * Q + a + 2
      have h1 : ∀ n, base0 + 1 ≤ n → n ≤ base0 + 1 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window m a 2 0 _ n (by omega)
          (by have hq : tri a + tri 2 + tri 0 = Q := by simp [Q, tri_zero, tri_two]
              rw [hq]; simp only [base0, tri_zero, tri_two]; omega) hlo hhi
      have h2 : ∀ n, base0 + 2 ≤ n → n ≤ base0 + 2 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window m a 2 1 _ n (by omega)
          (by have hq : tri a + tri 2 + tri 1 = Q := by simp [Q, tri_one, tri_two]
              rw [hq]; simp only [base0, tri_one, tri_two]; omega) hlo hhi
      have h3 : ∀ n, base0 + 3 ≤ n → n ≤ base0 + 3 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window m a 1 2 _ n (by omega)
          (by have hq : tri a + tri 1 + tri 2 = Q := by simp [Q, tri_one, tri_two]
              rw [hq]; simp only [base0, tri_one, tri_two]; omega) hlo hhi
      have h4 : ∀ n, base0 + tri a ≤ n → n ≤ base0 + tri a + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window m 2 a 0 _ n (by omega)
          (by have hq : tri 2 + tri a + tri 0 = Q := by simp [Q, tri_zero, tri_two]; omega
              rw [hq]; simp only [base0, tri_zero]; omega) hlo hhi
      have h5 : ∀ n, base0 + tri a + 1 ≤ n → n ≤ base0 + tri a + 1 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window m 2 a 1 _ n (by omega)
          (by have hq : tri 2 + tri a + tri 1 = Q := by simp [Q, tri_one, tri_two]; omega
              rw [hq]; simp only [base0, tri_one]; omega) hlo hhi
      have h6 : ∀ n, base0 + tri a + 3 ≤ n → n ≤ base0 + tri a + 3 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window m 1 a 2 _ n (by omega)
          (by have hq : tri 1 + tri a + tri 2 = Q := by simp [Q, tri_one, tri_two]
              rw [hq]; simp only [base0, tri_two]; omega) hlo hhi
      have h7 : ∀ n, base0 + 2 * tri a + 1 ≤ n → n ≤ base0 + 2 * tri a + 1 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window m 2 1 a _ n (by omega)
          (by have hq : tri 2 + tri 1 + tri a = Q := by simp [Q, tri_one, tri_two]; omega
              rw [hq]; simp only [base0, tri_one]; omega) hlo hhi
      have h8 : ∀ n, base0 + 2 * tri a + 2 ≤ n → n ≤ base0 + 2 * tri a + 2 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window m 1 2 a _ n (by omega)
          (by have hq : tri 1 + tri 2 + tri a = Q := by simp [Q, tri_one, tri_two]; omega
              rw [hq]; simp only [base0, tri_two]; omega) hlo hhi
      have hA := stitch_intervals (stitch_intervals h1 h2 (by omega) (by omega)) h3 (by omega) (by omega)
      have hB := stitch_intervals (stitch_intervals h4 h5 (by omega) (by omega)) h6 (by omega) (by omega)
      have hC := stitch_intervals h7 h8 (by omega) (by omega)
      have hAB := stitch_intervals hA hB (by omega) (by omega)
      have hABC := stitch_intervals hAB hC (by omega) (by omega)
      intro n hlo hhi
      have hBmin : Bmin m a 2 0 = base0 + 1 := by simp [Bmin, base0, Q, tri_zero, tri_two]; omega
      have hBmax : Bmax m a 2 0 = base0 + 2 * tri a + 2 := by
        simp [Bmax, base0, Q, zCount, tri_zero, tri_two, ha_ne0]; omega
      exact hABC n (by omega) (by have := le_trans hhi (min_le_left _ _); omega)
    · simp only [tri_two] at hQ_le hspread
      omega

/- Part 3: Pure polynomial `Q → Q + 1` overlap inequality -/

private lemma two_mul_tri_int (x : ℕ) : (2 : ℤ) * (tri x : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  have h := two_mul_tri x
  cases x with
  | zero => simp [tri]
  | succ k =>
    have hc : ((2 * tri (k + 1) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hc ⊢; linarith

private lemma f_sq_lower (a b c : ℕ) (hcan : Canonical a b c) :
    let Q : ℤ := (tri a : ℤ) + (tri b : ℤ) + (tri c : ℤ)
    let f : ℤ := ((tri a : ℤ) - (tri c : ℤ)) + (a + b + c : ℤ) + (zCount a b c : ℤ)
    24 * Q + 9 ≤ (2 * f - 3) ^ 2 := by
  dsimp only
  have h1 := two_mul_tri_int a
  have h2 := two_mul_tri_int b
  have h3 := two_mul_tri_int c
  have hba : (b : ℤ) ≤ a := by exact_mod_cast hcan.1
  have hcb : (c : ℤ) ≤ b := by exact_mod_cast hcan.2.1
  by_cases hc0 : c = 0
  · subst hc0
    have htc0 : (tri 0 : ℤ) = 0 := rfl
    by_cases hb0 : b = 0
    · subst hb0
      by_cases ha0 : a = 0
      · subst ha0; norm_num [tri, zCount]
      · have ha2 : (2 : ℤ) ≤ a := by have := hcan.2.2.1; omega
        have hz : (zCount a 0 0 : ℤ) = 2 := by simp [zCount, ha0]
        rw [hz, htc0]; nlinarith
    · have ha2 : (2 : ℤ) ≤ a := by have := hcan.1; have := hcan.2.2.2.1; omega
      have hb2 : (2 : ℤ) ≤ b := by have := hcan.2.2.2.1; omega
      have hz : (zCount a b 0 : ℤ) = 1 := by
        have ha0 : a ≠ 0 := by omega
        simp [zCount, ha0, hb0]
      rw [hz, htc0]
      nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - 2)]
  · have hc2 : (2 : ℤ) ≤ c := by have := hcan.2.2.2.2; omega
    have hz : (0 : ℤ) ≤ zCount a b c := by positivity
    have hd2 : 2 * ((tri a : ℤ) - (tri c : ℤ)) = ((a : ℤ) - c) * ((a : ℤ) + c - 1) := by
      linarith
    have hd_lb : 3 * ((a : ℤ) - c) ≤ 2 * ((tri a : ℤ) - (tri c : ℤ)) := by
      nlinarith
    have hquad : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - a * c ≤ ((a : ℤ) - c) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hcb)]
    nlinarith [sq_nonneg ((a : ℤ) - c), mul_nonneg (sub_nonneg.mpr (le_trans hcb hba)) hz]

private lemma g_sq_upper (a b c : ℕ) :
    let Q : ℤ := (tri a : ℤ) + (tri b : ℤ) + (tri c : ℤ)
    let S : ℤ := (a : ℤ) + (b : ℤ) + (c : ℤ)
    (2 * S - 3) ^ 2 ≤ 24 * Q + 9 := by
  dsimp only
  have h1 := two_mul_tri_int a
  have h2 := two_mul_tri_int b
  have h3 := two_mul_tri_int c
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((a : ℤ) - c)]

/-- Kernel-checked small-range verification of the overlap inequality for `Q ∈ [3, 8]`. -/
private def checkSmallOverlap (a b c a' b' c' : Fin 5) : Bool :=
  let ta := tri a.val; let tb := tri b.val; let tc := tri c.val
  let ta' := tri a'.val; let tb' := tri b'.val; let tc' := tri c'.val
  let okCan := b.val ≤ a.val && c.val ≤ b.val && a.val != 1 && b.val != 1 && c.val != 1
  let okCan' := b'.val ≤ a'.val && c'.val ≤ b'.val && a'.val != 1 && b'.val != 1 && c'.val != 1
  let q := ta + tb + tc
  let q' := ta' + tb' + tc'
  if okCan && okCan' && 3 ≤ q && q ≤ 8 && q' == q + 1 then
    decide (a'.val + b'.val + c'.val + 2 ≤
      (ta' - tc') + (ta - tc) + (a.val + b.val + c.val) + zCount a.val b.val c.val)
  else true

private lemma small_overlap_all :
    ∀ a b c a' b' c' : Fin 5, checkSmallOverlap a b c a' b' c' = true := by
  decide

private lemma sq_le_of_le_nonneg {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  nlinarith

private lemma caseA_S_bound {a a' : ℕ} (ha'4 : 4 ≤ a')
    (hta : (2 : ℤ) * (tri a : ℤ) = (a : ℤ) * ((a : ℤ) - 1))
    (hta' : (2 : ℤ) * (tri a' : ℤ) = (a' : ℤ) * ((a' : ℤ) - 1))
    (heq : (tri a : ℤ) = 3 * (tri a' : ℤ) - 1)
    (hale : a ≤ a' + 2) : False := by
  have hk : (4 : ℤ) ≤ a' := by omega
  have hal : (a : ℤ) ≤ (a' : ℤ) + 2 := by omega
  nlinarith

private lemma caseB_bound {Q : ℤ} {S' f : ℤ}
    (hS'6 : 6 ≤ S')
    (hfsq : 24 * Q + 9 ≤ (2 * f - 3) ^ 2)
    (hgsq : (2 * S' - 3) ^ 2 ≤ 24 * (Q + 1) + 9)
    (hf_nn : 0 ≤ 2 * f - 3) : S' ≤ f := by
  have hlt : (2 * S' - 5) ^ 2 < (2 * f - 3) ^ 2 := by nlinarith
  by_contra h
  have hle : 2 * f - 3 ≤ 2 * S' - 5 := by omega
  have := sq_le_of_le_nonneg hf_nn hle
  linarith

/-- For all `Q ≥ 3` and ANY canonical triples `(a, b, c)` for `Q` and `(a', b', c')` for `Q + 1`,
`Bmin m a' b' c' ≤ Bmax m a b c + (m - 2)`. -/
theorem eureka_step_overlap (m a b c a' b' c' : ℕ) (hm : 3 ≤ m)
    (hcan : Canonical a b c) (hcan' : Canonical a' b' c')
    (hQ_ge : 3 ≤ tri a + tri b + tri c)
    (hstep : tri a' + tri b' + tri c' = tri a + tri b + tri c + 1) :
    Bmin m a' b' c' ≤ Bmax m a b c + (m - 2) := by
  set Q := tri a + tri b + tri c
  have hkey : (tri b' + 2 * tri c' + a' + b' + c' + 1) ≤
      (tri b + 2 * tri a + a + b + c + zCount a b c) := by
    have hta_ge : tri c ≤ tri a := tri_mono (le_trans hcan.2.1 hcan.1)
    have hta'_ge : tri c' ≤ tri a' := tri_mono (le_trans hcan'.2.1 hcan'.1)
    suffices hsuf : a' + b' + c' + 2 ≤
        (tri a' - tri c') + (tri a - tri c) + (a + b + c) + zCount a b c by omega
    by_cases hQ_small : Q ≤ 8
    · have hle4 : ∀ x : ℕ, tri x ≤ 9 → x < 5 := by
        intro x hx; have := two_mul_tri x; by_contra hge; push Not at hge
        have : 20 ≤ x * (x - 1) := Nat.mul_le_mul hge (show 4 ≤ x - 1 by omega); omega
      have hchk := small_overlap_all
        ⟨a, hle4 a (by omega)⟩ ⟨b, hle4 b (by omega)⟩ ⟨c, hle4 c (by omega)⟩
        ⟨a', hle4 a' (by omega)⟩ ⟨b', hle4 b' (by omega)⟩ ⟨c', hle4 c' (by omega)⟩
      rcases hcan with ⟨hba, hcb, ha1, hb1, hc1⟩
      rcases hcan' with ⟨hba', hcb', ha'1, hb'1, hc'1⟩
      simpa [checkSmallOverlap, Q, hba, hcb, ha1, hb1, hc1, hba', hcb', ha'1, hb'1, hc'1,
        hQ_ge, hQ_small, hstep] using hchk
    · have hQ9 : (9 : ℤ) ≤ Q := by omega
      let f : ℤ := ((tri a : ℤ) - (tri c : ℤ)) + ((a : ℤ) + b + c) + (zCount a b c : ℤ)
      have hfsq : 24 * (Q : ℤ) + 9 ≤ (2 * f - 3) ^ 2 := f_sq_lower a b c hcan
      have hf_nn : (0 : ℤ) ≤ 2 * f - 3 := by
        have ha2 : 2 ≤ a := by
          have := hcan.2.2.1; by_contra hlt; push Not at hlt
          have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by have := hcan.1; omega
          have hc0 : c = 0 := by have := hcan.2.1; omega
          have hQ0 : Q = 0 := by simp [Q, ha0, hb0, hc0, tri_zero]
          omega
        omega
      by_cases hflat : a' = c'
      · have hb'_eq : b' = a' := by have := hcan'.1; have := hcan'.2.1; omega
        have hQ_3 : tri a + tri b + tri c + 1 = 3 * tri a' := by
          have h := hstep; rw [hb'_eq, ← hflat] at h; omega
        have ha'_ge4 : 4 ≤ a' := by
          by_contra hlt; push Not at hlt
          have h1 := tri_mono (show a' ≤ 3 by omega)
          simp only [tri_three] at h1
          omega
        have hstep_pred : tri a' = tri (a' - 1) + (a' - 1) := by
          have h := tri_succ (a' - 1)
          have hnat : a' - 1 + 1 = a' := by omega
          rw [hnat] at h; exact h
        have ha_ge : a' + 1 ≤ a := by
          by_contra hlt; push Not at hlt
          have h1 : tri a ≤ tri a' := tri_mono (by omega)
          have hb_le : b ≤ a' := by have := hcan.1; omega
          have hc_le : c ≤ a' := by have := hcan.2.1; omega
          by_cases hba_eq : b = a'
          · have hb_eq : tri b = tri a' := by rw [hba_eq]
            have ha_ge_b : tri a' ≤ tri a := by rw [← hb_eq]; exact tri_mono hcan.1
            have hc_lt : c ≤ a' - 1 := by
              by_contra hcge; push Not at hcge
              have h3 : tri a' ≤ tri c := tri_mono (by omega)
              omega
            have h2 := tri_mono hc_lt
            omega
          · have hb_lt : b ≤ a' - 1 := by omega
            have hc_lt : c ≤ a' - 1 := by have := hcan.2.1; omega
            have h2 := tri_mono hb_lt
            have h3 := tri_mono hc_lt
            omega
        have hc_le : c ≤ a' - 1 := by
          by_contra hgt; push Not at hgt
          have h1 := tri_mono ha_ge
          have h2 := tri_mono (show a' ≤ b by have := hcan.2.1; omega)
          have h3 : tri a' ≤ tri c := tri_mono (by omega)
          have hstep_t := tri_succ a'
          omega
        have hd_ge : 2 * a' - 1 ≤ tri a - tri c := by
          have h1 := tri_mono ha_ge
          have h2 := tri_mono hc_le
          have hs1 := tri_succ a'
          omega
        have hS_ge : a' + 3 ≤ a + b + c := by
          by_contra hlt; push Not at hlt
          have hb0 : b = 0 := by have := hcan.2.2.2.1; omega
          have hc0 : c = 0 := by have := hcan.2.2.2.2; omega
          have hta_eq : (tri a : ℤ) = 3 * (tri a' : ℤ) - 1 := by
            have : tri a = 3 * tri a' - 1 := by
              have hq := hQ_3
              rw [hb0, hc0, tri_zero] at hq; omega
            omega
          exact caseA_S_bound ha'_ge4 (two_mul_tri_int a) (two_mul_tri_int a') hta_eq (by omega)
        omega
      · have hlt' : c' < a' := by have := hcan'.1; have := hcan'.2.1; omega
        have ha'_ge4 : 4 ≤ a' := by
          by_contra hlt; push Not at hlt
          have h1 := tri_mono (show a' ≤ 3 by omega)
          have h2 := tri_mono (show b' ≤ 3 by have := hcan'.1; omega)
          have h3 := tri_mono (show c' ≤ 3 by omega)
          simp only [tri_three] at h1 h2 h3
          omega
        have hd'_ge3 : 3 ≤ tri a' - tri c' := by
          have h1 := tri_mono (show c' ≤ a' - 1 by omega)
          have hst := tri_succ (a' - 1)
          rw [show a' - 1 + 1 = a' by omega] at hst
          omega
        by_cases hS'_small : a' + b' + c' ≤ 5
        · have hb'0 : b' = 0 := by have := hcan'.2.2.2.1; omega
          have hc'0 : c' = 0 := by have := hcan'.2.2.2.2; omega
          have ha'5 : a' = 5 := by
            by_contra hne; have h1 := tri_mono (show a' ≤ 4 by omega)
            have : tri 4 = 6 := by decide
            have : tri a' + tri b' + tri c' = Q + 1 := hstep
            rw [hb'0, hc'0, tri_zero] at this; omega
          have hta'5 : tri a' = 10 := by rw [ha'5]; decide
          have htc'0 : tri c' = 0 := by rw [hc'0]; rfl
          omega
        · have hgsq : (2 * ((a' : ℤ) + b' + c') - 3) ^ 2 ≤ 24 * ((Q : ℤ) + 1) + 9 := by
            have h := g_sq_upper a' b' c'
            have hQ' : (tri a' : ℤ) + (tri b' : ℤ) + (tri c' : ℤ) = (Q : ℤ) + 1 := by exact_mod_cast hstep
            simpa [hQ'] using h
          have hf_ge_S' : ((a' : ℤ) + b' + c') ≤ f :=
            caseB_bound (by omega) hfsq hgsq hf_nn
          omega
  unfold Bmin Bmax
  have hstep_m : (m - 1) * (tri a' + tri b' + tri c') = (m - 1) * (tri a + tri b + tri c) + (m - 1) := by
    rw [hstep, mul_add, mul_one]
  omega

/- Part 4: Base range `[0, 3 * m + 3]` and induction to `m * (m + 1)` -/

/-- For all `m ≥ 4`, `conjecture4` holds for all `n ≤ 3 * m + 3`. -/
theorem conjecture4_le_three_mul_add_three (m n : ℕ) (hm : 4 ≤ m) (hn : n ≤ 3 * m + 3) :
    Conjecture4At m n := by
  by_cases h2m : n ≤ 2 * m
  · exact conjecture4_le_two_mul m n (by omega) h2m
  by_cases h1 : n = 2 * m + 1
  · subst h1
    exact covers_tri_window m 0 1 2 (m + 4) (2 * m + 1) (by omega)
      (by simp [tri_zero, tri_one, tri_two]; omega) (by omega) (by omega)
  by_cases h2 : n = 2 * m + 2
  · subst h2
    exact covers_tri_window m 1 1 2 (m + 5) (2 * m + 2) (by omega)
      (by simp [tri_one, tri_two]; omega) (by omega) (by omega)
  have hQ2 := canonical_covers_of_spread_le m 2 2 0 (by omega)
    ⟨le_rfl, by omega, by omega, by omega, by omega⟩ (by simp [tri_zero, tri_two]; omega)
  apply hQ2 n
  · simp [Bmin, tri_zero, tri_two]; omega
  · simp [Bmax, zCount, tri_zero, tri_two]; omega

private theorem covers_upto_Q (m : ℕ) (hm : 4 ≤ m) :
    ∀ k : ℕ, 3 + k ≤ m + 1 →
      ∃ a b c : ℕ, Canonical a b c ∧ tri a + tri b + tri c = 3 + k ∧
        ∀ n, n ≤ min (Bmax m a b c + (m - 3)) (m * (m + 1)) → Conjecture4At m n := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨3, 0, 0, ⟨by omega, by omega, by omega, by omega, by omega⟩, by simp [tri_three, tri_zero], ?_⟩
    intro n hn
    by_cases hbase : n ≤ 3 * m + 3
    · exact conjecture4_le_three_mul_add_three m n hm hbase
    · have hBmin : Bmin m 3 0 0 = 3 * m := by simp [Bmin, tri_three, tri_zero]; omega
      exact canonical_covers_upto_quad m 3 0 0 hm
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp [tri_three, tri_zero]; omega)
        n (by omega) hn
  | succ k ih =>
    intro hk
    obtain ⟨a, b, c, hcan, hQ, hcov⟩ := ih (by omega)
    obtain ⟨a', b', c', hcan', hQ'⟩ := gauss_eureka_canonical (3 + (k + 1))
    have hQ'' : tri a' + tri b' + tri c' = 3 + (k + 1) := hQ'.symm
    refine ⟨a', b', c', hcan', hQ'', ?_⟩
    intro n hn
    have hov := eureka_step_overlap m a b c a' b' c' (by omega) hcan hcan' (by omega) (by omega)
    by_cases hprev : n ≤ Bmax m a b c + (m - 3)
    · exact hcov n (le_min hprev (le_trans hn (min_le_right _ _)))
    · exact canonical_covers_upto_quad m a' b' c' hm hcan' (by omega) n (by omega) hn

/- Part 5: Headline Quadratic Regime Theorems -/

/-- **Main Theorem (Target 1 Quadratic Regime):**
`OeisA160324.conjecture4` holds unconditionally for ALL `m > 2` and ALL `n ≤ m * (m + 1)`. -/
theorem conjecture4_quadratic (m n : ℕ) (hm : 2 < m) (hn : n ≤ m * (m + 1)) :
    Conjecture4At m n := by
  by_cases hm3 : m = 3
  · subst hm3
    exact conjecture4_m3_le_40 n (by omega)
  · have hm4 : 4 ≤ m := by omega
    obtain ⟨a, b, c, hcan, hQ, hcov⟩ := covers_upto_Q m hm4 (m - 2) (by omega)
    have hQ_eq : tri a + tri b + tri c = m + 1 := by omega
    apply hcov n
    refine le_min ?_ hn
    have hBmax_ge : m * (m + 1) ≤ Bmax m a b c + (m - 3) := by
      unfold Bmax
      rw [hQ_eq]
      have hmul : (m - 1) * (m + 1) + (m + 1) = m * (m + 1) := by
        have : m - 1 + 1 = m := by omega
        calc (m - 1) * (m + 1) + (m + 1) = (m - 1 + 1) * (m + 1) := by ring
          _ = m * (m + 1) := by rw [this]
      have ha_ge2 : 2 ≤ a := by
        by_contra hlt; push Not at hlt
        have : a ≤ 1 := by omega
        have hb : b ≤ 1 := by have := hcan.1; omega
        have hc : c ≤ 1 := by have := hcan.2.1; omega
        have : tri a = 0 := by interval_cases a <;> decide
        have : tri b = 0 := by interval_cases b <;> decide
        have : tri c = 0 := by interval_cases c <;> decide
        omega
      have hta_ge : tri c ≤ tri a := tri_mono (le_trans hcan.2.1 hcan.1)
      omega
    exact le_trans hn hBmax_ge

/-- **Corollary (`conjecture2` Quadratic Regime):**
`OeisA160324.conjecture2` holds unconditionally for ALL `m > 2` and ALL `n ≤ m * (m + 1)`. -/
theorem conjecture2_quadratic (m n : ℕ) (hm : 2 < m) (hn : n ≤ m * (m + 1)) :
    Conjecture2At m n :=
  conjecture2At_of_conjecture4At m n hm (conjecture4_quadratic m n hm hn)

end OeisA160324
