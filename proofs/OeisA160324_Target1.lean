module

public import FormalConjectures.OEIS.«160324»

/-!
# OEIS A160324 Conjecture 4 (Target 1) — Algebraic Reductions & Certified Bounds

Zero-gap Lean 4 formalizations supporting the attack on `OeisA160324.conjecture4`:
- Triangular-number decomposition (`three_polygonal_decomp`) over `ℕ` (no subtraction truncation).
- Completing-the-square & weighted ternary sum-of-squares identities over `ℤ`.
- Remainder-window overlap covering lemmas modulo `m - 1`.
- Unconditional small-range proof `conjecture4_le_two_mul` (`n ≤ 2 * m` for all `m > 2`).
- Kernel-checked finite certificates `conjecture4_m3_le_40` and `conjecture4_m4_le_40`.
- Patch v1.1 implication `conjecture2At_of_conjecture4At` (`conjecture4 → conjecture2`) and corollaries.
-/

@[expose] public section

namespace OeisA160324

/-- The `x`-th triangular number `T(x) = x * (x - 1) / 2` (matching `polygonalNumber`). -/
def tri (x : ℕ) : ℕ := x * (x - 1) / 2

/-- `x * (x - 1)` is always even for natural numbers `x`. -/
lemma even_mul_pred (x : ℕ) : 2 ∣ x * (x - 1) := by
  induction x with
  | zero => simp
  | succ n ih =>
    rcases n with _ | k
    · simp
    · have : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [Nat.add_sub_cancel, this]
      exact dvd_add ih ⟨k + 1, rfl⟩

/-- Twice the `x`-th triangular number equals `x * (x - 1)`. -/
lemma two_mul_tri (x : ℕ) : 2 * tri x = x * (x - 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (even_mul_pred x)

/-- Definition unfolding of `polygonalNumber` in terms of `tri`. -/
lemma polygonalNumber_eq_tri (k x : ℕ) :
    polygonalNumber k x = (k - 2) * tri x + x := rfl

@[simp] lemma polygonalNumber_zero (k : ℕ) : polygonalNumber k 0 = 0 := by
  simp [polygonalNumber]

@[simp] lemma polygonalNumber_one (k : ℕ) : polygonalNumber k 1 = 1 := by
  simp [polygonalNumber]

@[simp] lemma polygonalNumber_two (k : ℕ) (hk : 2 ≤ k) : polygonalNumber k 2 = k := by
  unfold polygonalNumber
  omega

/-- Triangular-number decomposition of the three consecutive polygonal numbers in `conjecture4`. -/
theorem three_polygonal_decomp (m x1 x2 x3 : ℕ) (hm : 1 ≤ m) :
    polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 =
      (m - 1) * (tri x1 + tri x2 + tri x3) + (tri x2 + 2 * tri x3) + (x1 + x2 + x3) := by
  simp only [polygonalNumber_eq_tri]
  have h1 : m + 1 - 2 = m - 1 := by omega
  have h2 : m + 2 - 2 = (m - 1) + 1 := by omega
  have h3 : m + 3 - 2 = (m - 1) + 2 := by omega
  rw [h1, h2, h3]
  ring

/-- Completing-the-square identity in `ℤ` for a single polygonal number. -/
theorem completing_the_square_int (k x : ℕ) (hk : 2 ≤ k) :
    8 * ((k : ℤ) - 2) * (polygonalNumber k x : ℤ) + ((k : ℤ) - 4) ^ 2 =
      (2 * ((k : ℤ) - 2) * (x : ℤ) - ((k : ℤ) - 4)) ^ 2 := by
  have ht : (2 : ℤ) * (tri x : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
    have hnat : 2 * tri x = x * (x - 1) := two_mul_tri x
    rcases x with _ | x'
    · simp [tri]
    · have : ((2 * tri (x' + 1) : ℕ) : ℤ) = (((x' + 1) * x' : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast at this ⊢
      linarith
  have hp : (polygonalNumber k x : ℤ) = ((k : ℤ) - 2) * (tri x : ℤ) + (x : ℤ) := by
    have h := polygonalNumber_eq_tri k x
    have hc : ((polygonalNumber k x : ℕ) : ℤ) = (((k - 2) * tri x + x : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub hk] at hc
    exact hc
  rw [hp]
  linear_combination 4 * ((k : ℤ) - 2) ^ 2 * ht

/-- Weighted ternary sum-of-squares reformulation of `conjecture4` over `ℤ`. -/
theorem weighted_three_squares_int (m x1 x2 x3 r n : ℕ) (hm : 2 < m)
    (hn : n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 +
      polygonalNumber (m + 3) x3 + r) :
    let a : ℤ := (m : ℤ) - 1
    let b : ℤ := (m : ℤ)
    let c : ℤ := (m : ℤ) + 1
    let u1 : ℤ := 2 * a * (x1 : ℤ) - (a - 2)
    let u2 : ℤ := 2 * b * (x2 : ℤ) - (b - 2)
    let u3 : ℤ := 2 * c * (x3 : ℤ) - (c - 2)
    8 * a * b * c * ((n : ℤ) - (r : ℤ)) +
      b * c * (a - 2) ^ 2 + a * c * (b - 2) ^ 2 + a * b * (c - 2) ^ 2 =
      b * c * u1 ^ 2 + a * c * u2 ^ 2 + a * b * u3 ^ 2 := by
  dsimp only
  have h1 := completing_the_square_int (m + 1) x1 (by omega)
  have h2 := completing_the_square_int (m + 2) x2 (by omega)
  have h3 := completing_the_square_int (m + 3) x3 (by omega)
  push_cast at h1 h2 h3
  have hnz : (n : ℤ) - (r : ℤ) =
      (polygonalNumber (m + 1) x1 : ℤ) + (polygonalNumber (m + 2) x2 : ℤ) +
      (polygonalNumber (m + 3) x3 : ℤ) := by
    have hc : ((n : ℕ) : ℤ) =
        ((polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 +
          polygonalNumber (m + 3) x3 + r : ℕ) : ℤ) := by
      exact_mod_cast hn
    push_cast at hc
    linarith
  rw [hnz]
  linear_combination
    ((m : ℤ) * ((m : ℤ) + 1)) * h1 +
    (((m : ℤ) - 1) * ((m : ℤ) + 1)) * h2 +
    (((m : ℤ) - 1) * (m : ℤ)) * h3

/-- Two remainder windows `[s1, s1 + m - 3]` and `[s2, s2 + m - 3]` whose starting points
differ by at most `m - 2` cover a contiguous interval `[s1, s2 + m - 3]` with no gaps. -/
theorem overlap_covers_interval (m s1 s2 t : ℕ) (hm : 3 ≤ m)
    (hlo : s1 ≤ s2) (hgap : s2 - s1 ≤ m - 2)
    (ht_lo : s1 ≤ t) (ht_hi : t ≤ s2 + (m - 3)) :
    (∃ r ≤ m - 3, t = s1 + r) ∨ (∃ r ≤ m - 3, t = s2 + r) := by
  by_cases h : t < s2
  · left
    exact ⟨t - s1, by omega, by omega⟩
  · right
    exact ⟨t - s2, by omega, by omega⟩

/-- If two shifts `s1 ≤ s2` satisfy `1 ≤ s2 - s1 ≤ m - 2`, their two remainder windows of width
`m - 2` cover every residue class modulo `m - 1`. -/
theorem overlap_covers_all_residues (m s1 s2 target : ℕ) (hm : 3 ≤ m)
    (hlo : s1 ≤ s2) (hgap_lo : 1 ≤ s2 - s1) (hgap_hi : s2 - s1 ≤ m - 2) :
    ∃ r ≤ m - 3,
      (s1 + r) % (m - 1) = target % (m - 1) ∨ (s2 + r) % (m - 1) = target % (m - 1) := by
  have hmod_pos : 0 < m - 1 := by omega
  let d : ℕ := (target + (m - 1) - s1 % (m - 1)) % (m - 1)
  have hd_lt : d < m - 1 := Nat.mod_lt _ hmod_pos
  have hcong : (s1 + d) % (m - 1) = target % (m - 1) := by
    have hs : s1 % (m - 1) < m - 1 := Nat.mod_lt _ hmod_pos
    have hstep1 : (s1 + d) % (m - 1) = (s1 + (target + (m - 1) - s1 % (m - 1))) % (m - 1) := by
      dsimp only [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : s1 + (target + (m - 1) - s1 % (m - 1)) = target + (s1 / (m - 1) + 1) * (m - 1) := by
      have hdiv := Nat.div_add_mod s1 (m - 1)
      have hmul : (s1 / (m - 1) + 1) * (m - 1) = (m - 1) * (s1 / (m - 1)) + (m - 1) := by ring
      omega
    rw [hstep1, heq, Nat.add_mul_mod_self_right]
  have hmem := overlap_covers_interval m s1 s2 (s1 + d) hm hlo hgap_hi
    (Nat.le_add_right s1 d) (by omega)
  rcases hmem with ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
  · exact ⟨r, hr, Or.inl (by rw [← heq]; exact hcong)⟩
  · exact ⟨r, hr, Or.inr (by rw [← heq]; exact hcong)⟩

/-- Helper predicate stating the existential conclusion of `OeisA160324.conjecture4` at `(m, n)`. -/
def Conjecture4At (m n : ℕ) : Prop :=
  ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 ∧
    n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r

/-- `conjecture4` holds unconditionally for all `m > 2` and all `n ≤ 2 * m`. -/
theorem conjecture4_le_two_mul (m n : ℕ) (hm : 2 < m) (hn : n ≤ 2 * m) :
    Conjecture4At m n := by
  by_cases h0 : n = 0
  · subst h0; exact ⟨0, 0, 0, 0, by omega, by simp⟩
  by_cases h1 : n = 1
  · subst h1; exact ⟨1, 0, 0, 0, by omega, by simp⟩
  by_cases h2 : n = 2
  · subst h2; exact ⟨1, 1, 0, 0, by omega, by simp⟩
  by_cases h3 : n ≤ m
  · exact ⟨1, 1, 1, n - 3, by omega, by simp; omega⟩
  by_cases h4 : n = m + 1
  · subst h4
    exact ⟨2, 0, 0, 0, by omega, by simp [polygonalNumber_two (m + 1) (by omega)]⟩
  by_cases h5 : n = m + 2
  · subst h5
    exact ⟨2, 1, 0, 0, by omega, by simp [polygonalNumber_two (m + 1) (by omega)]⟩
  exact ⟨2, 1, 1, n - (m + 3), by omega, by
    simp [polygonalNumber_two (m + 1) (by omega)]
    omega⟩

/-- Boolean checker for a candidate `(x1, x2, x3, r)` witness of `conjecture4`. -/
def checkWitness (m n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x1, x2, x3, r) := w
  decide (r ≤ m - 3 ∧
    n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r)

lemma conjecture4At_of_checkWitness {m n : ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (h : checkWitness m n w = true) : Conjecture4At m n := by
  rcases w with ⟨x1, x2, x3, r⟩
  simp only [checkWitness, decide_eq_true_eq] at h
  exact ⟨x1, x2, x3, r, h.1, h.2⟩

/-- Verified witness table for `m = 3`, `0 ≤ n ≤ 40` (from `certificates/bounded_witnesses_smoke.json`). -/
def witnessM3 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 1, 0)
  | 2 => (0, 1, 1, 0)
  | 3 => (1, 1, 1, 0)
  | 4 => (2, 0, 0, 0)
  | 5 => (2, 0, 1, 0)
  | 6 => (0, 0, 2, 0)
  | 7 => (0, 1, 2, 0)
  | 8 => (1, 1, 2, 0)
  | 9 => (2, 2, 0, 0)
  | 10 => (2, 0, 2, 0)
  | 11 => (0, 2, 2, 0)
  | 12 => (1, 2, 2, 0)
  | 13 => (0, 3, 1, 0)
  | 14 => (1, 3, 1, 0)
  | 15 => (0, 0, 3, 0)
  | 16 => (0, 1, 3, 0)
  | 17 => (1, 1, 3, 0)
  | 18 => (0, 3, 2, 0)
  | 19 => (2, 0, 3, 0)
  | 20 => (0, 2, 3, 0)
  | 21 => (1, 2, 3, 0)
  | 22 => (2, 3, 2, 0)
  | 23 => (4, 1, 2, 0)
  | 24 => (2, 2, 3, 0)
  | 25 => (3, 1, 3, 0)
  | 26 => (5, 0, 1, 0)
  | 27 => (0, 3, 3, 0)
  | 28 => (0, 0, 4, 0)
  | 29 => (0, 1, 4, 0)
  | 30 => (1, 1, 4, 0)
  | 31 => (2, 3, 3, 0)
  | 32 => (2, 0, 4, 0)
  | 33 => (0, 2, 4, 0)
  | 34 => (1, 2, 4, 0)
  | 35 => (0, 5, 0, 0)
  | 36 => (3, 3, 3, 0)
  | 37 => (2, 2, 4, 0)
  | 38 => (3, 1, 4, 0)
  | 39 => (4, 4, 1, 0)
  | 40 => (0, 3, 4, 0)
  | _ => (0, 0, 0, 0)

/-- Verified witness table for `m = 4`, `0 ≤ n ≤ 40` (from `certificates/bounded_witnesses_smoke.json`). -/
def witnessM4 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 1, 0)
  | 2 => (0, 1, 1, 0)
  | 3 => (1, 1, 1, 0)
  | 4 => (1, 1, 1, 1)
  | 5 => (2, 0, 0, 0)
  | 6 => (2, 0, 1, 0)
  | 7 => (0, 0, 2, 0)
  | 8 => (0, 1, 2, 0)
  | 9 => (1, 1, 2, 0)
  | 10 => (1, 1, 2, 1)
  | 11 => (2, 2, 0, 0)
  | 12 => (2, 0, 2, 0)
  | 13 => (0, 2, 2, 0)
  | 14 => (1, 2, 2, 0)
  | 15 => (0, 3, 0, 0)
  | 16 => (0, 3, 1, 0)
  | 17 => (1, 3, 1, 0)
  | 18 => (0, 0, 3, 0)
  | 19 => (0, 1, 3, 0)
  | 20 => (1, 1, 3, 0)
  | 21 => (2, 3, 1, 0)
  | 22 => (0, 3, 2, 0)
  | 23 => (2, 0, 3, 0)
  | 24 => (0, 2, 3, 0)
  | 25 => (1, 2, 3, 0)
  | 26 => (1, 2, 3, 1)
  | 27 => (2, 3, 2, 0)
  | 28 => (3, 3, 1, 0)
  | 29 => (2, 2, 3, 0)
  | 30 => (3, 0, 3, 0)
  | 31 => (3, 1, 3, 0)
  | 32 => (3, 1, 3, 1)
  | 33 => (0, 3, 3, 0)
  | 34 => (0, 0, 4, 0)
  | 35 => (0, 1, 4, 0)
  | 36 => (1, 1, 4, 0)
  | 37 => (5, 1, 1, 0)
  | 38 => (2, 3, 3, 0)
  | 39 => (2, 0, 4, 0)
  | 40 => (0, 2, 4, 0)
  | _ => (0, 0, 0, 0)

/-- Kernel-checked finite certificate: `conjecture4` holds for `m = 3` and all `n ≤ 40`. -/
theorem conjecture4_m3_le_40 (n : ℕ) (hn : n ≤ 40) : Conjecture4At 3 n := by
  have h : ∀ k ≤ 40, checkWitness 3 k (witnessM3 k) = true := by decide
  exact conjecture4At_of_checkWitness (h n hn)

/-- Kernel-checked finite certificate: `conjecture4` holds for `m = 4` and all `n ≤ 40`. -/
theorem conjecture4_m4_le_40 (n : ℕ) (hn : n ≤ 40) : Conjecture4At 4 n := by
  have h : ∀ k ≤ 40, checkWitness 4 k (witnessM4 k) = true := by decide
  exact conjecture4At_of_checkWitness (h n hn)

/-- Helper predicate matching the existential conclusion of `OeisA160324.conjecture2` at `(m, n)`. -/
def Conjecture2At (m n : ℕ) : Prop :=
  ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (x i)

/-- Patch v1.1 corollary: `conjecture4` at `(m, n)` implies `conjecture2` at `(m, n)`
by setting `x 0 = x1`, `x 1 = x2`, `x 2 = x3`, `r` trailing coordinates to `1`,
and the remaining `m - 3 - r` trailing coordinates to `0`. -/
theorem conjecture2At_of_conjecture4At (m n : ℕ) (hm : 2 < m) (h : Conjecture4At m n) :
    Conjecture2At m n := by
  rcases h with ⟨x1, x2, x3, r, hr, hn⟩
  let g : ℕ → ℕ := fun k =>
    if k = 0 then x1
    else if k = 1 then x2
    else if k = 2 then x3
    else if k < 3 + r then 1
    else 0
  let f : ℕ → ℕ := fun k => polygonalNumber (m + k + 1) (g k)
  refine ⟨fun i => g i.val, ?_⟩
  have hsum : (∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (g i.val)) =
      ∑ k ∈ Finset.range m, f k := by
    exact Fin.sum_univ_eq_sum_range f m
  rw [hsum]
  have hm_split : m = 3 + r + (m - 3 - r) := by omega
  conv_rhs => rw [hm_split, Finset.sum_range_add, Finset.sum_range_add]
  have h012 : ∑ k ∈ Finset.range 3, f k =
      polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 := by
    simp [Finset.sum_range_succ, f, g]
  have hr_sum : ∑ k ∈ Finset.range r, f (3 + k) = r := by
    calc
      ∑ k ∈ Finset.range r, f (3 + k)
          = ∑ _k ∈ Finset.range r, 1 := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk_lt : k < r := Finset.mem_range.mp hk
            have h1 : 3 + k ≠ 1 := by omega
            have h2 : 3 + k ≠ 2 := by omega
            have hlt : 3 + k < 3 + r := by omega
            simp [f, g, h1, h2, hlt]
      _ = r := by simp
  have h0_sum : ∑ k ∈ Finset.range (m - 3 - r), f (3 + r + k) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k _hk
    have h1 : 3 + r + k ≠ 1 := by omega
    have h2 : 3 + r + k ≠ 2 := by omega
    have hge : ¬ (3 + r + k < 3 + r) := by omega
    simp [f, g, h1, h2, hge]
  rw [h012, hr_sum, h0_sum, add_zero]
  exact hn

/-- Corollary: `conjecture2` holds unconditionally for all `m > 2` and all `n ≤ 2 * m`. -/
theorem conjecture2_le_two_mul (m n : ℕ) (hm : 2 < m) (hn : n ≤ 2 * m) :
    Conjecture2At m n :=
  conjecture2At_of_conjecture4At m n hm (conjecture4_le_two_mul m n hm hn)

/-- Kernel-checked corollary: `conjecture2` holds for `m = 3` and all `n ≤ 40`. -/
theorem conjecture2_m3_le_40 (n : ℕ) (hn : n ≤ 40) : Conjecture2At 3 n :=
  conjecture2At_of_conjecture4At 3 n (by omega) (conjecture4_m3_le_40 n hn)

/-- Kernel-checked corollary: `conjecture2` holds for `m = 4` and all `n ≤ 40`. -/
theorem conjecture2_m4_le_40 (n : ℕ) (hn : n ≤ 40) : Conjecture2At 4 n :=
  conjecture2At_of_conjecture4At 4 n (by omega) (conjecture4_m4_le_40 n hn)

end OeisA160324
