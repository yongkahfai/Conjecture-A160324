module

public import GaussEureka
public import OeisA160324_SquareDivisors

/-!
# Complete Legendre Three-Square Theorem via Ankeny's 1957 Geometry-of-Numbers Proof

Building strictly on the verified `v3.1` modules (`GaussEureka.lean` and
`OeisA160324_SquareDivisors.lean`, both unmodified), we prove the final remaining
congruence classes `N ≡ 1, 5 (mod 8)` and complete Legendre's classic characterization:

- `sum_three_squares_of_mod_eight_eq_one_or_five`: every `N ≡ 1, 5 (mod 8)` is a sum of
  three integer squares, via the direct symmetric Ankeny Gram matrix
  `A = !![N, 0, 1; 0, 2 * q, b; 1, b, c]` (no prime-square descent needed).
- `not_sum_three_squares_of_four_pow_mul_eight_add_seven`: necessity via mod-8 square
  residues and 2-adic descent.
- `legendre_sum_three_squares_int_iff` and `legendre_sum_three_squares_iff`:
  `N` is a sum of three squares iff `N ≠ 4 ^ a * (8 * b + 7)`.
-/

@[expose] public section

namespace LegendreThreeSquares

open scoped Matrix

private lemma modEq_coprime_left {a b m : ℕ} (h : a ≡ b [MOD m]) :
    a.Coprime m ↔ b.Coprime m := by
  change Nat.gcd a m = 1 ↔ Nat.gcd b m = 1
  rw [Nat.ModEq] at h
  rw [Nat.gcd_comm a m, Nat.gcd_rec m a, h, ← Nat.gcd_rec m b, Nat.gcd_comm m b]

/-- **Legendre's Three-Square Theorem for `N ≡ 1, 5 (mod 8)`** (direct Ankeny Gram matrix). -/
theorem sum_three_squares_of_mod_eight_eq_one_or_five (N : ℕ) (hN : N % 8 = 1 ∨ N % 8 = 5) :
    ∃ x y z : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  by_cases hN1 : N = 1
  · subst hN1; exact ⟨1, 0, 0, by norm_num⟩
  have hN5 : 5 ≤ N := by omega
  have hN4 : N % 4 = 1 := by omega
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  let a4 : ℕ := if N % 8 = 1 then 1 else 3
  let rN : ℕ := (N - 1) / 2
  have h2rN : 2 * rN + 1 = N := by omega
  have hcop_4N : (4 : ℕ).Coprime N := by
    have h2 : (2 : ℕ).Coprime N := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.pow_left 2
  let crt := Nat.chineseRemainder hcop_4N a4 rN
  let a₀ : ℕ := crt.val
  have ha0_4 : a₀ % 4 = a4 := by
    have h : a₀ % 4 = a4 % 4 := crt.property.1
    have hlt : a4 < 4 := by dsimp only [a4]; split_ifs <;> omega
    omega
  have ha0_N : a₀ ≡ rN [MOD N] := crt.property.2
  have hcop_a0_4 : a₀.Coprime 4 := by
    have ha0_odd : a₀ % 2 = 1 := by dsimp only [a4] at ha0_4; split_ifs at ha0_4 <;> omega
    have h2 : (2 : ℕ).Coprime a₀ := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : a₀ % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.symm.pow_right 2
  have hcop_a0_N : a₀.Coprime N := by
    refine (modEq_coprime_left ha0_N).mpr ?_
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    have hg1 : Nat.gcd rN N ∣ rN := Nat.gcd_dvd_left rN N
    have hg2 : Nat.gcd rN N ∣ N := Nat.gcd_dvd_right rN N
    have hg_one : Nat.gcd rN N ∣ 1 := by
      have : Nat.gcd rN N ∣ 2 * rN := dvd_mul_of_dvd_right hg1 2
      exact (Nat.dvd_add_right this).mp (by rwa [h2rN])
    exact Nat.eq_one_of_dvd_one hg_one
  have hcop_a0_4N : a₀.Coprime (4 * N) := hcop_a0_4.mul_right hcop_a0_N
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (by omega) hcop_a0_4N
  have hq4 : q % 4 = a4 := by
    have h : q % 4 = a₀ % 4 := hq_mod.of_dvd (show 4 ∣ 4 * N from ⟨N, rfl⟩)
    omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by dsimp only [a4] at hq4; split_ifs at hq4 <;> omega)
  have hq_mod_N : q ≡ rN [MOD N] :=
    (hq_mod.of_dvd (show N ∣ 4 * N from ⟨4, by ring⟩)).trans ha0_N
  have hN_dvd_2q1 : N ∣ 2 * q + 1 := by
    have h2q : 2 * q ≡ 2 * rN [MOD N] := hq_mod_N.mul_left 2
    have h1 : 2 * q + 1 ≡ 2 * rN + 1 [MOD N] := h2q.add_right 1
    rw [h2rN] at h1
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)
  obtain ⟨k_nat, hk_nat⟩ := hN_dvd_2q1
  have h2q_mod_neg1 : (2 * (q : ℤ)) ≡ -1 [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(k_nat : ℤ), by
      have hkz : 2 * (q : ℤ) + 1 = (N : ℤ) * (k_nat : ℤ) := by exact_mod_cast hk_nat
      linarith⟩
  have hj_negN_q : jacobiSym (-(N : ℤ)) q = 1 := by
    rw [show (-(N : ℤ)) = (-1 : ℤ) * (N : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd,
      ← jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hN4]
    have hj_2qN : jacobiSym (2 : ℤ) N * jacobiSym (q : ℤ) N = 1 := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' h2q_mod_neg1,
        jacobiSym.at_neg_one hN_odd, ZMod.χ₄_nat_mod_four, hN4]
      rfl
    have hj_2N_eq : jacobiSym (2 : ℤ) N = if N % 8 = 1 then 1 else -1 := by
      rw [jacobiSym.at_two hN_odd]
      rcases hN with h1 | h5
      · simp only [h1, ↓reduceIte]
        rw [ZMod.χ₈_nat_mod_eight, h1]; decide
      · have hne : N % 8 ≠ 1 := by omega
        simp only [hne, ↓reduceIte]
        rw [ZMod.χ₈_nat_mod_eight, h5]; decide
    have hj_qN : jacobiSym (q : ℤ) N = if N % 8 = 1 then 1 else -1 := by
      by_cases h1 : N % 8 = 1
      · simp only [h1, ↓reduceIte] at hj_2N_eq ⊢; rw [hj_2N_eq, one_mul] at hj_2qN; exact hj_2qN
      · simp only [h1, ↓reduceIte] at hj_2N_eq ⊢; rw [hj_2N_eq] at hj_2qN; linarith
    rw [ZMod.χ₄_nat_mod_four, hq4, hj_qN]
    by_cases h1 : N % 8 = 1 <;> simp [a4, h1]
  have : Fact q.Prime := ⟨hq_prime⟩
  have hN_ne0 : ((N : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : (q : ℤ) ∣ (N : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hd_n : q ∣ N := by exact_mod_cast hd
    have := Nat.le_of_dvd (by omega) hd_n
    omega
  have hnegN_ne0 : ((-(N : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have : ((N : ℤ) : ZMod q) = 0 := by
      have : ((-(N : ℤ) : ℤ) : ZMod q) = -((N : ℤ) : ZMod q) := by push_cast; ring
      rw [this] at h0; exact neg_eq_zero.mp h0
    exact hN_ne0 this
  have hsq : IsSquare ((-(N : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hj_negN_q
    exact (legendreSym.eq_one_iff q hnegN_ne0).mp hj_negN_q
  obtain ⟨r, hr⟩ := hsq
  let b₀ : ZMod q := r * (N : ZMod q)⁻¹
  let b : ℤ := if b₀.val % 2 = 1 then (b₀.val : ℤ) else (b₀.val : ℤ) + (q : ℤ)
  have hb_odd : Odd b := by
    by_cases h : b₀.val % 2 = 1
    · have heq_n : b₀.val = 2 * (b₀.val / 2) + 1 := by omega
      exact ⟨((b₀.val / 2 : ℕ) : ℤ), by simp only [b, h, ↓reduceIte]; exact_mod_cast heq_n⟩
    · have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
      have heq_n : b₀.val + q = 2 * ((b₀.val + q) / 2) + 1 := by omega
      exact ⟨(((b₀.val + q) / 2 : ℕ) : ℤ), by simp only [b, h, ↓reduceIte]; exact_mod_cast heq_n⟩
  have h2q_dvd_Nb2_1 : (2 * (q : ℤ)) ∣ (N : ℤ) * b ^ 2 + 1 := by
    have hcop_2q : IsCoprime (2 : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; have h0 : q % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
        have h1 : q % 2 = 1 := Nat.odd_iff.mp hq_odd; omega))
    refine hcop_2q.mul_dvd ?_ ?_
    · rcases hb_odd with ⟨jb, hjb⟩
      rcases hN_odd with ⟨jN, hjN⟩
      have hNz : (N : ℤ) = 2 * (jN : ℤ) + 1 := by exact_mod_cast hjN
      refine ⟨4 * (jN : ℤ) * jb ^ 2 + 4 * (jN : ℤ) * jb + (jN : ℤ) + 2 * jb ^ 2 + 2 * jb + 1, ?_⟩
      rw [hjb, hNz]; ring
    · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
      have hb_z : (b : ZMod q) = b₀ := by
        by_cases h : b₀.val % 2 = 1 <;> simp [b, h]
      push_cast
      rw [hb_z]
      have hNne : (N : ZMod q) ≠ 0 := by simpa using hN_ne0
      have hr2 : r * r = -(N : ZMod q) := by simpa using hr.symm
      have hb2 : (N : ZMod q) * b₀ ^ 2 = -1 := by
        dsimp only [b₀]
        calc (N : ZMod q) * (r * (N : ZMod q)⁻¹) ^ 2
            = (N : ZMod q) * (r * r) * ((N : ZMod q)⁻¹ * (N : ZMod q)⁻¹) := by ring
          _ = -(N : ZMod q) * ((N : ZMod q) * (N : ZMod q)⁻¹) * (N : ZMod q)⁻¹ := by
                rw [hr2]; ring
          _ = -(N : ZMod q) * 1 * (N : ZMod q)⁻¹ := by rw [mul_inv_cancel₀ hNne]
          _ = -1 := by rw [mul_one, neg_mul, mul_inv_cancel₀ hNne]
      rw [hb2]; ring
  let k : ℤ := (k_nat : ℤ)
  have hk_eq : (N : ℤ) * k = 2 * (q : ℤ) + 1 := by
    have hcast : ((N * k_nat : ℕ) : ℤ) = ((2 * q + 1 : ℕ) : ℤ) := by exact_mod_cast hk_nat.symm
    push_cast at hcast; exact hcast
  have h2q_dvd_b2k : (2 * (q : ℤ)) ∣ b ^ 2 + k := by
    have hcop_2q_N : IsCoprime (2 * (q : ℤ)) (N : ℤ) := by
      have hcop_2N : (2 : ℕ).Coprime N := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; have : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
      have hcop_qN : q.Coprime N := hq_prime.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      simpa using Nat.isCoprime_iff_coprime.mpr (hcop_2N.mul_left hcop_qN)
    refine hcop_2q_N.dvd_of_dvd_mul_left ?_
    have hEq : (N : ℤ) * (b ^ 2 + k) = ((N : ℤ) * b ^ 2 + 1) + 2 * (q : ℤ) := by linarith
    rw [hEq]
    exact dvd_add h2q_dvd_Nb2_1 (dvd_refl _)
  obtain ⟨c, hc⟩ := h2q_dvd_b2k
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(N : ℤ), 0, 1;
       0, 2 * (q : ℤ), b;
       1, b, c]
  have hA_sym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h2qc : 2 * (q : ℤ) * c - b ^ 2 = k := by linarith
    linear_combination (N : ℤ) * h2qc + hk_eq
  let sqN : ℝ := Real.sqrt (N : ℝ)
  let sq2q : ℝ := Real.sqrt (2 * (q : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
    linarith
  have hsqN_pos : 0 < sqN := Real.sqrt_pos.mpr hN_pos
  have hsq2q_pos : 0 < sq2q := Real.sqrt_pos.mpr h2q_pos
  have hsqN_sq : sqN ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
  have hsq2q_sq : sq2q ^ 2 = 2 * (q : ℝ) := Real.sq_sqrt (le_of_lt h2q_pos)
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    !![sqN, 0, 1 / sqN;
       0, sq2q, (b : ℝ) / sq2q;
       0, 0, 1 / (sqN * sq2q)]
  have hL_det : |L.det| = 1 := by
    have hdet_eq : L.det = sqN * sq2q * (1 / (sqN * sq2q)) := by
      rw [Matrix.det_fin_three]; simp [L]
    rw [hdet_eq]
    have hval : sqN * sq2q * (1 / (sqN * sq2q)) = 1 := by
      field_simp [ne_of_gt hsqN_pos, ne_of_gt hsq2q_pos]
    rw [hval, abs_one]
  have hgram : ∀ v : Fin 3 → ℤ,
      ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) = ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
    intro v
    have h2qcr : 2 * (q : ℝ) * (c : ℝ) - (b : ℝ) ^ 2 = (k : ℝ) := by
      have : 2 * (q : ℤ) * c - b ^ 2 = k := by linarith
      exact_mod_cast this
    have hkr : (N : ℝ) * (k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hk_eq
    have hrel : 2 * (N : ℝ) * (q : ℝ) * (c : ℝ) =
        (N : ℝ) * (b : ℝ) ^ 2 + 2 * (q : ℝ) + 1 := by
      linear_combination (N : ℝ) * h2qcr + hkr
    simp only [A, L, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    field_simp [ne_of_gt hsqN_pos, ne_of_gt hsq2q_pos]
    ring_nf
    rw [show sqN ^ 4 = (sqN ^ 2) ^ 2 by ring, show sq2q ^ 4 = (sq2q ^ 2) ^ 2 by ring,
      hsqN_sq, hsq2q_sq]
    linear_combination (v 2 : ℝ) ^ 2 * hrel
  obtain ⟨x, y, z, hxyz⟩ :=
    GaussEureka.unimodular_three_represents_sq A L hA_sym hA_det hL_det hgram ![1, 0, 0]
  have h00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ A.mulVec ![1, 0, 0] = (N : ℤ) := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨x, y, z, by rwa [h00] at hxyz⟩

private lemma int_sq_mod8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)

private lemma int_sq_mod4 (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)

private lemma two_dvd_of_four_dvd_sum_three_sq {x y z : ℤ}
    (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y ∧ (2 : ℤ) ∣ z := by
  have hx := int_sq_mod4 x
  have hy := int_sq_mod4 y
  have hz := int_sq_mod4 z
  have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  have hx0 : x ^ 2 % 4 = 0 := by omega
  have hy0 : y ^ 2 % 4 = 0 := by omega
  have hz0 : z ^ 2 % 4 = 0 := by omega
  have hd : ∀ t : ℤ, t ^ 2 % 4 = 0 → (2 : ℤ) ∣ t := by
    intro t ht
    by_contra hnd
    have hodd : t % 2 = 1 := by omega
    have h4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases h4 with h1 | h1 <;> (rw [sq, Int.mul_emod, h1] at ht; norm_num at ht)
  exact ⟨hd x hx0, hd y hy0, hd z hz0⟩

/-- Necessity direction of Legendre's Three-Square Theorem: no integer of the form
`4 ^ a * (8 * b + 7)` is a sum of three squares. -/
theorem not_sum_three_squares_of_four_pow_mul_eight_add_seven (a b : ℕ) :
    ¬ ∃ x y z : ℤ, ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  induction a with
  | zero =>
    rintro ⟨x, y, z, hxyz⟩
    have hx := int_sq_mod8 x
    have hy := int_sq_mod8 y
    have hz := int_sq_mod8 z
    simp only [pow_zero, one_mul] at hxyz
    have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by omega
    omega
  | succ a ih =>
    rintro ⟨x, y, z, hxyz⟩
    have h4_dvd : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      refine ⟨((4 ^ a * (8 * b + 7) : ℕ) : ℤ), ?_⟩
      have hpow : (4 ^ (a + 1) * (8 * b + 7) : ℕ) = 4 * (4 ^ a * (8 * b + 7)) := by ring
      have hc : ((4 ^ (a + 1) * (8 * b + 7) : ℕ) : ℤ) = 4 * ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) := by
        exact_mod_cast hpow
      linarith
    obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩ := two_dvd_of_four_dvd_sum_three_sq h4_dvd
    apply ih
    refine ⟨x', y', z', ?_⟩
    have hpow : (4 ^ (a + 1) * (8 * b + 7) : ℕ) = 4 * (4 ^ a * (8 * b + 7)) := by ring
    have hc : ((4 ^ (a + 1) * (8 * b + 7) : ℕ) : ℤ) = 4 * ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) := by
      exact_mod_cast hpow
    rw [hc, hx', hy', hz'] at hxyz
    linarith

/-- **Legendre's Three-Square Theorem (integer squares form)**:
A natural number `N` is a sum of three integer squares iff it is not of the form
`4 ^ a * (8 * b + 7)`. -/
theorem legendre_sum_three_squares_int_iff (N : ℕ) :
    (∃ x y z : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 + z ^ 2) ↔
      ¬ ∃ a b : ℕ, N = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro h ⟨a, b, rfl⟩
    exact not_sum_three_squares_of_four_pow_mul_eight_add_seven a b h
  · intro hnot
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases h0 : N = 0
      · subst h0; exact ⟨0, 0, 0, by norm_num⟩
      by_cases h4 : 4 ∣ N
      · obtain ⟨M, hM⟩ := h4
        have hM_lt : M < N := by omega
        have hM_not : ¬ ∃ a b : ℕ, M = 4 ^ a * (8 * b + 7) := by
          rintro ⟨a, b, rfl⟩
          exact hnot ⟨a + 1, b, by rw [hM]; ring⟩
        obtain ⟨x, y, z, hxyz⟩ := ih M hM_lt hM_not
        refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
        have hc : (N : ℤ) = 4 * (M : ℤ) := by exact_mod_cast hM
        rw [hc, hxyz]; ring
      · have hmod8 : N % 8 = 1 ∨ N % 8 = 2 ∨ N % 8 = 3 ∨ N % 8 = 5 ∨ N % 8 = 6 ∨ N % 8 = 7 := by
          omega
        rcases hmod8 with h1 | h2 | h3 | h5 | h6 | h7
        · exact sum_three_squares_of_mod_eight_eq_one_or_five N (Or.inl h1)
        · obtain ⟨s, t, u, hstu⟩ := OeisA160324.sum_three_squares_of_two_mul_odd (N / 2) (by omega)
          have hN_eq : (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) := by omega
          exact ⟨s, t, u, by linarith⟩
        · exact GaussEureka.sum_three_squares_of_mod_eight_eq_three N h3
        · exact sum_three_squares_of_mod_eight_eq_one_or_five N (Or.inr h5)
        · obtain ⟨s, t, u, hstu⟩ := OeisA160324.sum_three_squares_of_two_mul_odd (N / 2) (by omega)
          have hN_eq : (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) := by omega
          exact ⟨s, t, u, by linarith⟩
        · exfalso; exact hnot ⟨0, N / 8, by omega⟩

/-- **Legendre's Three-Square Theorem (natural squares form)**:
A natural number `N` is a sum of three natural squares iff it is not of the form
`4 ^ a * (8 * b + 7)`. -/
theorem legendre_sum_three_squares_iff (N : ℕ) :
    (∃ x y z : ℕ, N = x ^ 2 + y ^ 2 + z ^ 2) ↔
      ¬ ∃ a b : ℕ, N = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩
    refine (legendre_sum_three_squares_int_iff N).mp ⟨(x : ℤ), (y : ℤ), (z : ℤ), ?_⟩
    exact_mod_cast hxyz
  · intro hnot
    obtain ⟨x, y, z, hxyz⟩ := (legendre_sum_three_squares_int_iff N).mpr hnot
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have hc : (N : ℤ) = ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; simpa [sq_abs] using hxyz
    exact_mod_cast hc

end LegendreThreeSquares
