module

public import FormalConjectures.OEIS.«160324»
public import GaussEureka
public import OeisA160324_Target1
public import OeisA160324_Quadratic
public import OeisA160324_SuperQuadratic

/-!
# OEIS A160324 Phase 4 (`v3.1`) — Square-Divisor Rotations, `conjecture1` Bridge & Super-Cubic Degree Tower

Building strictly on the immutable `v2.0` proof suite (`GaussEureka`,
`OeisA160324_Target1`, `OeisA160324_Quadratic`, `OeisA160324_SuperQuadratic`),
we prove unconditionally (zero `sorry`, zero `native_decide`, standard Lean axioms only):

1. **Part 1 (`m = 3` Orthogonal Sphere Bijection & Even-Sphere Three-Squares Theorem):**
   - `m3_orthogonal_sphere_int` and `m3_of_orthogonal_cone`: exact orthogonal octant
     bijection between `n = x² + p₅(y) + p₆(z)` and `s² + t² + u² = 2(6n + 1)`.
   - `sum_three_squares_of_two_mul_odd`: direct Ankeny Gram construction via
     `GaussEureka.unimodular_three_represents_sq` proving every `2M` (`M` odd) is a sum of 3 squares.

2. **Part 2 (`m = 3` Euler/Hurwitz Similarity Rotations & Positive-Density Progressions):**
   - `euler_rot_norm_sq`: integer `3×3` orthogonal similarities `Rᵀ R = d² I₃`.
   - `conjecture4_m3_pos_density_49`: `∀ k, Conjecture4At 3 (2401 * k + 400)` (0-split Weyl cover, 22 matrices, density `1/2401`).
   - `conjecture4_m3_pos_density_35`: `∀ k, Conjecture4At 3 (1225 * k + 204)` (2-way Weyl split, 19+17 matrices, density `1/1225`).
   - Immediate `Conjecture2At 3` corollaries and direct `OeisA160324.conjecture1` (`0 < a n`)
     bridge corollaries (`~0.1216%` combined union density).

3. **Part 3 (General `m ≥ 4` Remainder-Window Forced Square Divisors):**
   - `exists_remainder_dvd_sq`: for odd `d` coprime to `(m - 1)m(m + 1)` with `m ≥ d² + 2`,
     every `n` admits `r ≤ m - 3` forcing `d² ∣ 8(m - 1)m(m + 1)(n - r) + C_m`.

4. **Part 4 (Polygonal Buffer-Squaring Engine for `conjecture2`):**
   - `conjecture2_buffer_extend`: generic `Nat.findGreatest` buffer-squaring combinator.
   - `conjecture4_slack2_interval` (`r ≤ m - 5` on `[3m, (m - 1)(m - 4)]`).
   - `conjecture2_quintic`: `∀ m ≥ 40, ∀ n ≤ m^5 / 32, Conjecture2At m n`.
   - `eureka_step_overlap_general` and `conjecture2_degree_tower`:
     `∀ t m n, max 128 (16 * (4 * t + 10)^2) ≤ m → n ≤ 32 * m * (m / 64)^(2^t) → Conjecture2At m n`.

5. **Part 5 (Direct `OeisA160324.conjecture1` Bridge Corollaries):**
   - `conjecture1_exists_of_conjecture4At_three`: unpacks `Conjecture4At 3 n` to `∃ x y z, x² + p₅(y) + p₆(z) = n`.
   - `conjecture1_of_conjecture4At_three`: proves `0 < OeisA160324.a n` directly from `Conjecture4At 3 n`.
   - `conjecture1_pos_density_49` and `conjecture1_pos_density_35`: unconditional positive-density
     progressions directly for Sun's `conjecture1` (`2401 * k + 400` and `1225 * k + 204`).
-/

@[expose] public section

namespace OeisA160324

open scoped Matrix

/- Part 1: `m = 3` Orthogonal Sphere Bijection & Even-Sphere Three-Squares Theorem -/

/-- Exact cross-term-free orthogonal identity for `m = 3`, `r = 0`:
`s = 2x + 3y + 2z - 1`, `t = 2x - 3y + 2z`, `u = 2x - 4z + 1`. -/
theorem m3_orthogonal_sphere_int (x y z : ℤ) :
    (2 * x + 3 * y + 2 * z - 1) ^ 2 + (2 * x - 3 * y + 2 * z) ^ 2 + (2 * x - 4 * z + 1) ^ 2 =
      12 * x ^ 2 + 6 * (3 * y ^ 2 - y) + 12 * (2 * z ^ 2 - z) + 2 := by
  ring

/-- Exact congruence & positivity-cone inversion yielding `Conjecture4At 3 n`
from any sphere point `s² + t² + u² = 2(6n + 1)` in the orthogonal octant cone. -/
theorem m3_of_orthogonal_cone (n : ℕ) (s t u : ℤ)
    (hsphere : s ^ 2 + t ^ 2 + u ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (h1_mod : (6 : ℤ) ∣ s - t + 1) (h1_nn : 0 ≤ s - t + 1)
    (h2_mod : (12 : ℤ) ∣ s + t - 2 * u + 3) (h2_nn : 0 ≤ s + t - 2 * u + 3)
    (h3_mod : (6 : ℤ) ∣ s + t + u) (h3_nn : 0 ≤ s + t + u) :
    Conjecture4At 3 n := by
  obtain ⟨y_z, hy_z⟩ := h1_mod
  obtain ⟨z_z, hz_z⟩ := h2_mod
  obtain ⟨x_z, hx_z⟩ := h3_mod
  have hy_nn : 0 ≤ y_z := by omega
  have hz_nn : 0 ≤ z_z := by omega
  have hx_nn : 0 ≤ x_z := by omega
  let x : ℕ := x_z.toNat
  let y : ℕ := y_z.toNat
  let z : ℕ := z_z.toNat
  have hx_eq : (x : ℤ) = x_z := Int.toNat_of_nonneg hx_nn
  have hy_eq : (y : ℤ) = y_z := Int.toNat_of_nonneg hy_nn
  have hz_eq : (z : ℤ) = z_z := Int.toNat_of_nonneg hz_nn
  have hs_lin : s = 2 * (x : ℤ) + 3 * (y : ℤ) + 2 * (z : ℤ) - 1 := by linarith
  have ht_lin : t = 2 * (x : ℤ) - 3 * (y : ℤ) + 2 * (z : ℤ) := by linarith
  have hu_lin : u = 2 * (x : ℤ) - 4 * (z : ℤ) + 1 := by linarith
  have hident := m3_orthogonal_sphere_int (x : ℤ) (y : ℤ) (z : ℤ)
  rw [← hs_lin, ← ht_lin, ← hu_lin, hsphere] at hident
  have hn_int : 2 * (n : ℤ) = 2 * (x : ℤ) ^ 2 + (3 * (y : ℤ) ^ 2 - (y : ℤ)) + 2 * (2 * (z : ℤ) ^ 2 - (z : ℤ)) := by
    linarith
  have hp4 : (polygonalNumber 4 x : ℤ) = (x : ℤ) ^ 2 := by
    have h := completing_the_square_int 4 x (by norm_num)
    have h4 : ((4 : ℤ) - 2) = 2 := by norm_num
    have h0 : ((4 : ℤ) - 4) = 0 := by norm_num
    push_cast at h
    nlinarith
  have hp5 : 2 * (polygonalNumber 5 y : ℤ) = 3 * (y : ℤ) ^ 2 - (y : ℤ) := by
    have h := completing_the_square_int 5 y (by norm_num)
    push_cast at h
    nlinarith
  have hp6 : (polygonalNumber 6 z : ℤ) = 2 * (z : ℤ) ^ 2 - (z : ℤ) := by
    have h := completing_the_square_int 6 z (by norm_num)
    push_cast at h
    nlinarith
  have heq_z : (n : ℤ) =
      (polygonalNumber 4 x : ℤ) + (polygonalNumber 5 y : ℤ) + (polygonalNumber 6 z : ℤ) + 0 := by
    linarith
  exact ⟨x, y, z, 0, le_rfl, by exact_mod_cast heq_z⟩

private lemma modEq_coprime_left' {a b m : ℕ} (h : a ≡ b [MOD m]) :
    a.Coprime m ↔ b.Coprime m := by
  change Nat.gcd a m = 1 ↔ Nat.gcd b m = 1
  rw [Nat.ModEq] at h
  rw [Nat.gcd_comm a m, Nat.gcd_rec m a, h, ← Nat.gcd_rec m b, Nat.gcd_comm m b]

/-- **Even-Sphere Three-Squares Theorem (Ankeny Gram Construction)**:
For every odd natural number `M`, `2 * M` is a sum of three integer squares. -/
theorem sum_three_squares_of_two_mul_odd (M : ℕ) (hM : M % 2 = 1) :
    ∃ s t u : ℤ, (2 * M : ℤ) = s ^ 2 + t ^ 2 + u ^ 2 := by
  by_cases hM1 : M = 1
  · subst hM1; exact ⟨1, 1, 0, by norm_num⟩
  have hM3 : 3 ≤ M := by omega
  have hM_odd : Odd M := Nat.odd_iff.mpr hM
  let a8 : ℕ := if M % 4 = 1 then 1 else 3
  have hcop_8M : (8 : ℕ).Coprime M := by
    have h2 : (2 : ℕ).Coprime M := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.pow_left 3
  let crt := Nat.chineseRemainder hcop_8M a8 (M - 1)
  let a₀ : ℕ := crt.val
  have ha0_8 : a₀ % 8 = a8 := by
    have h : a₀ % 8 = a8 % 8 := crt.property.1
    have hlt : a8 < 8 := by dsimp only [a8]; split_ifs <;> omega
    omega
  have ha0_M : a₀ ≡ M - 1 [MOD M] := crt.property.2
  have hcop_a0_8 : a₀.Coprime 8 := by
    have ha0_odd : a₀ % 2 = 1 := by dsimp only [a8] at ha0_8; split_ifs at ha0_8 <;> omega
    have h2 : (2 : ℕ).Coprime a₀ := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : a₀ % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.symm.pow_right 3
  have hcop_a0_M : a₀.Coprime M := by
    refine (modEq_coprime_left' ha0_M).mpr ?_
    have hM_eq : M = (M - 1) + 1 := by omega
    rw [hM_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_a0_8M : a₀.Coprime (8 * M) := hcop_a0_8.mul_right hcop_a0_M
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * M) (by omega) hcop_a0_8M
  have hq8 : q % 8 = a8 := by
    have h : q % 8 = a₀ % 8 := hq_mod.of_dvd (show 8 ∣ 8 * M from ⟨M, rfl⟩)
    omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by dsimp only [a8] at hq8; split_ifs at hq8 <;> omega)
  have hq_mod_M : q ≡ M - 1 [MOD M] :=
    (hq_mod.of_dvd (show M ∣ 8 * M from ⟨8, by ring⟩)).trans ha0_M
  have hM_dvd_q1 : M ∣ q + 1 := by
    have h1 : (q : ℤ) ≡ (M - 1 : ℤ) [ZMOD (M : ℤ)] := by
      have hcast : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
      simpa [hcast] using (Int.natCast_modEq_iff.mpr hq_mod_M)
    have h2 : (M : ℤ) ∣ (q : ℤ) + 1 := by
      obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp h1
      exact ⟨-w + 1, by linarith⟩
    exact_mod_cast h2
  have h2M_dvd_q1 : 2 * M ∣ q + 1 := by
    have hcop_2M : (2 : ℕ).Coprime M := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    have h2_dvd : 2 ∣ q + 1 := by
      rcases hq_odd with ⟨j, hj⟩
      exact ⟨j + 1, by omega⟩
    exact hcop_2M.mul_dvd_of_dvd_of_dvd h2_dvd hM_dvd_q1
  obtain ⟨k_nat, hk_nat⟩ := h2M_dvd_q1
  have hq_mod_neg1_M : (q : ℤ) ≡ -1 [ZMOD (M : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(k_nat : ℤ) * 2, by
      have hkz : (q : ℤ) + 1 = 2 * (M : ℤ) * (k_nat : ℤ) := by exact_mod_cast hk_nat
      linarith⟩
  have hj_neg2M_q : jacobiSym (-2 * (M : ℤ)) q = 1 := by
    rw [show (-2 * (M : ℤ)) = (-2 : ℤ) * (M : ℤ) by ring, jacobiSym.mul_left]
    by_cases hM4 : M % 4 = 1
    · have hq8_1 : q % 8 = 1 := by simpa [a8, hM4] using hq8
      have hq4_1 : q % 4 = 1 := by omega
      have hj_neg2 : jacobiSym (-2 : ℤ) q = 1 := by
        rw [jacobiSym.at_neg_two hq_odd]
        have hqz : (q : ZMod 8) = 1 := by rw [← ZMod.natCast_mod q 8, hq8_1]; rfl
        change (match (q : ZMod 8) with
          | 0 => 0 | 2 => 0 | 4 => 0 | 6 => 0
          | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1) = 1
        rw [hqz]
      have hj_Mq : jacobiSym (M : ℤ) q = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' hM_odd hq4_1,
          jacobiSym.mod_left' hq_mod_neg1_M, jacobiSym.at_neg_one hM_odd,
          ZMod.χ₄_nat_mod_four, hM4]
        rfl
      rw [hj_neg2, hj_Mq, one_mul]
    · have hM4_3 : M % 4 = 3 := by omega
      have hq8_3 : q % 8 = 3 := by simpa [a8, hM4] using hq8
      have hq4_3 : q % 4 = 3 := by omega
      have hj_neg2 : jacobiSym (-2 : ℤ) q = 1 := by
        rw [jacobiSym.at_neg_two hq_odd]
        have hqz : (q : ZMod 8) = 3 := by rw [← ZMod.natCast_mod q 8, hq8_3]; rfl
        change (match (q : ZMod 8) with
          | 0 => 0 | 2 => 0 | 4 => 0 | 6 => 0
          | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1) = 1
        rw [hqz]
      have hj_Mq : jacobiSym (M : ℤ) q = 1 := by
        have hqr := jacobiSym.quadratic_reciprocity_three_mod_four hM4_3 hq4_3
        have hj_qM : jacobiSym (q : ℤ) M = -1 := by
          rw [jacobiSym.mod_left' hq_mod_neg1_M, jacobiSym.at_neg_one hM_odd,
            ZMod.χ₄_nat_mod_four, hM4_3]
          rfl
        omega
      rw [hj_neg2, hj_Mq, one_mul]
  have : Fact q.Prime := ⟨hq_prime⟩
  have h2M_ne0 : ((2 * (M : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : (q : ℤ) ∣ 2 * (M : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hd_n : q ∣ 2 * M := by exact_mod_cast hd
    have := Nat.le_of_dvd (by omega) hd_n
    omega
  have hneg2M_ne0 : ((-2 * (M : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have : ((2 * (M : ℤ) : ℤ) : ZMod q) = 0 := by
      have : ((-2 * (M : ℤ) : ℤ) : ZMod q) = -((2 * (M : ℤ) : ℤ) : ZMod q) := by push_cast; ring
      rw [this] at h0; exact neg_eq_zero.mp h0
    exact h2M_ne0 this
  have hsq : IsSquare ((-2 * (M : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hj_neg2M_q
    exact (legendreSym.eq_one_iff q hneg2M_ne0).mp hj_neg2M_q
  obtain ⟨r, hr⟩ := hsq
  let b₀ : ZMod q := r * (2 * (M : ZMod q))⁻¹
  let b : ℤ := (b₀.val : ℤ)
  have hq_dvd_2Mb2_1 : (q : ℤ) ∣ 2 * (M : ℤ) * b ^ 2 + 1 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    have hb_z : (b : ZMod q) = b₀ := by simp [b]
    push_cast
    rw [hb_z]
    have hb2 : (2 * (M : ZMod q)) * (b₀ ^ 2) = -1 := by
      dsimp only [b₀]
      have h2ne : (2 * (M : ZMod q)) ≠ 0 := by simpa using h2M_ne0
      have hr2 : r * r = -(2 * (M : ZMod q)) := by simpa using hr.symm
      calc
        (2 * (M : ZMod q)) * (r * (2 * (M : ZMod q))⁻¹) ^ 2
            = (2 * (M : ZMod q)) * (r * r) * ((2 * (M : ZMod q))⁻¹ * (2 * (M : ZMod q))⁻¹) := by ring
        _ = -(2 * (M : ZMod q)) * ((2 * (M : ZMod q)) * (2 * (M : ZMod q))⁻¹) * (2 * (M : ZMod q))⁻¹ := by
              rw [hr2]; ring
        _ = -(2 * (M : ZMod q)) * 1 * (2 * (M : ZMod q))⁻¹ := by rw [mul_inv_cancel₀ h2ne]
        _ = -1 := by rw [mul_one, neg_mul, mul_inv_cancel₀ h2ne]
    calc
      2 * (M : ZMod q) * b₀ ^ 2 + 1 = -1 + 1 := by rw [hb2]
      _ = 0 := by ring
  let k : ℤ := (k_nat : ℤ)
  have hk_eq : 2 * (M : ℤ) * k = (q : ℤ) + 1 := by
    have hcast : ((2 * M * k_nat : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := by exact_mod_cast hk_nat.symm
    push_cast at hcast
    exact hcast
  have hq_dvd_b2k : (q : ℤ) ∣ b ^ 2 + k := by
    have hcop_q_2M : IsCoprime (q : ℤ) (2 * (M : ℤ)) := by
      have hcop_nat : q.Coprime (2 * M) := hq_prime.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      simpa using Nat.isCoprime_iff_coprime.mpr hcop_nat
    refine hcop_q_2M.dvd_of_dvd_mul_left ?_
    have hEq : 2 * (M : ℤ) * (b ^ 2 + k) = (2 * (M : ℤ) * b ^ 2 + 1) + (q : ℤ) := by linarith
    rw [hEq]
    exact dvd_add hq_dvd_2Mb2_1 (dvd_refl _)
  obtain ⟨c, hc⟩ := hq_dvd_b2k
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![2 * (M : ℤ), 0, 1;
       0, (q : ℤ), b;
       1, b, c]
  have hA_sym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hqc : (q : ℤ) * c - b ^ 2 = k := by linarith
    linear_combination (2 * (M : ℤ)) * hqc + hk_eq
  let sq2M : ℝ := Real.sqrt (2 * (M : ℝ))
  let sqq : ℝ := Real.sqrt (q : ℝ)
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  have hsq2M_pos : 0 < sq2M := Real.sqrt_pos.mpr h2M_pos
  have hsqq_pos : 0 < sqq := Real.sqrt_pos.mpr hq_pos
  have hsq2M_sq : sq2M ^ 2 = 2 * (M : ℝ) := Real.sq_sqrt (le_of_lt h2M_pos)
  have hsqq_sq : sqq ^ 2 = (q : ℝ) := Real.sq_sqrt (le_of_lt hq_pos)
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    !![sq2M, 0, 1 / sq2M;
       0, sqq, (b : ℝ) / sqq;
       0, 0, 1 / (sq2M * sqq)]
  have hL_det : |L.det| = 1 := by
    have hdet_eq : L.det = sq2M * sqq * (1 / (sq2M * sqq)) := by
      rw [Matrix.det_fin_three]; simp [L]
    rw [hdet_eq]
    have hval : sq2M * sqq * (1 / (sq2M * sqq)) = 1 := by
      field_simp [ne_of_gt hsq2M_pos, ne_of_gt hsqq_pos]
    rw [hval, abs_one]
  have hgram : ∀ v : Fin 3 → ℤ,
      ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) = ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
    intro v
    have hqcr : (q : ℝ) * (c : ℝ) - (b : ℝ) ^ 2 = (k : ℝ) := by
      have : (q : ℤ) * c - b ^ 2 = k := by linarith
      exact_mod_cast this
    have hkr : 2 * (M : ℝ) * (k : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hk_eq
    have hrel : 2 * (M : ℝ) * (q : ℝ) * (c : ℝ) =
        2 * (M : ℝ) * (b : ℝ) ^ 2 + (q : ℝ) + 1 := by
      linear_combination 2 * (M : ℝ) * hqcr + hkr
    simp only [A, L, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    field_simp [ne_of_gt hsq2M_pos, ne_of_gt hsqq_pos]
    ring_nf
    rw [show sq2M ^ 4 = (sq2M ^ 2) ^ 2 by ring, show sqq ^ 4 = (sqq ^ 2) ^ 2 by ring, hsq2M_sq, hsqq_sq]
    linear_combination (v 2 : ℝ) ^ 2 * hrel
  obtain ⟨s, t, u, hstu⟩ := GaussEureka.unimodular_three_represents_sq A L hA_sym hA_det hL_det hgram ![1, 0, 0]
  have h00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ A.mulVec ![1, 0, 0] = 2 * (M : ℤ) := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨s, t, u, by rwa [h00] at hstu⟩

/- Part 2: `m = 3` Euler/Hurwitz Similarity Rotations & Positive-Density Progressions -/

/-- Lightweight integer `3 × 3` matrix for similarity rotations `Rᵀ R = d² I₃`. -/
structure IntMat3 where
  a11 : ℤ
  a12 : ℤ
  a13 : ℤ
  a21 : ℤ
  a22 : ℤ
  a23 : ℤ
  a31 : ℤ
  a32 : ℤ
  a33 : ℤ
  deriving DecidableEq

def IntMat3.s (R : IntMat3) (x y z : ℤ) : ℤ := R.a11 * x + R.a12 * y + R.a13 * z
def IntMat3.t (R : IntMat3) (x y z : ℤ) : ℤ := R.a21 * x + R.a22 * y + R.a23 * z
def IntMat3.u (R : IntMat3) (x y z : ℤ) : ℤ := R.a31 * x + R.a32 * y + R.a33 * z

/-- Exact column-orthogonality predicate `Rᵀ R = d² I₃`. -/
def IntMat3.isOrthSim (R : IntMat3) (d : ℤ) : Prop :=
  R.a11 ^ 2 + R.a21 ^ 2 + R.a31 ^ 2 = d ^ 2 ∧
  R.a12 ^ 2 + R.a22 ^ 2 + R.a32 ^ 2 = d ^ 2 ∧
  R.a13 ^ 2 + R.a23 ^ 2 + R.a33 ^ 2 = d ^ 2 ∧
  R.a11 * R.a12 + R.a21 * R.a22 + R.a31 * R.a32 = 0 ∧
  R.a11 * R.a13 + R.a21 * R.a23 + R.a31 * R.a33 = 0 ∧
  R.a12 * R.a13 + R.a22 * R.a23 + R.a32 * R.a33 = 0

/-- Every integer similarity `Rᵀ R = d² I₃` scales Euclidean norm squared by `d²`. -/
theorem euler_rot_norm_sq (R : IntMat3) (d s0 t0 u0 : ℤ) (hR : R.isOrthSim d) :
    (R.s s0 t0 u0) ^ 2 + (R.t s0 t0 u0) ^ 2 + (R.u s0 t0 u0) ^ 2 =
      d ^ 2 * (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) := by
  rcases hR with ⟨h11, h22, h33, h12, h13, h23⟩
  unfold IntMat3.s IntMat3.t IntMat3.u
  linear_combination
    s0 ^ 2 * h11 + t0 ^ 2 * h22 + u0 ^ 2 * h33 +
    2 * s0 * t0 * h12 + 2 * s0 * u0 * h13 + 2 * t0 * u0 * h23

private lemma weyl_sort (s' t' u' : ℤ) :
    ∃ s0 t0 u0 : ℤ,
      s0 ≥ t0 ∧ t0 ≥ u0 ∧ u0 ≥ 0 ∧
      s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = s' ^ 2 + t' ^ 2 + u' ^ 2 := by
  let a := |s'|; let b := |t'|; let c := |u'|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 = s' ^ 2 + t' ^ 2 + u' ^ 2 := by
    simp [a, b, c, sq_abs]
  by_cases hab : b ≤ a
  · by_cases hbc : c ≤ b
    · exact ⟨a, b, c, hab, hbc, hc, hsq⟩
    · by_cases hac : c ≤ a
      · exact ⟨a, c, b, hac, le_of_not_ge hbc, hb, by linarith⟩
      · exact ⟨c, a, b, le_of_not_ge hac, hab, hb, by linarith⟩
  · by_cases hac : c ≤ a
    · exact ⟨b, a, c, le_of_not_ge hab, hac, hc, by linarith⟩
    · by_cases hbc : c ≤ b
      · exact ⟨b, c, a, hbc, le_of_not_ge hac, ha, by linarith⟩
      · exact ⟨c, b, a, le_of_not_ge hbc, le_of_not_ge hab, ha, by linarith⟩

private def IntMat3.rayOk (R : IntMat3) (r : ℤ × ℤ × ℤ) : Bool :=
  let s := R.s r.1 r.2.1 r.2.2
  let t := R.t r.1 r.2.1 r.2.2
  let u := R.u r.1 r.2.1 r.2.2
  decide (0 ≤ s - t ∧ 0 ≤ s + t - 2 * u ∧ 0 ≤ s + t + u)

private lemma rayOk_sound {R : IntMat3} {r : ℤ × ℤ × ℤ} (h : R.rayOk r = true) :
    0 ≤ R.s r.1 r.2.1 r.2.2 - R.t r.1 r.2.1 r.2.2 ∧
    0 ≤ R.s r.1 r.2.1 r.2.2 + R.t r.1 r.2.1 r.2.2 - 2 * R.u r.1 r.2.1 r.2.2 ∧
    0 ≤ R.s r.1 r.2.1 r.2.2 + R.t r.1 r.2.1 r.2.2 + R.u r.1 r.2.1 r.2.2 := by
  simpa [IntMat3.rayOk] using h

private def IntMat3.isOrthSimB (R : IntMat3) (d : ℤ) : Bool :=
  decide (R.a11 ^ 2 + R.a21 ^ 2 + R.a31 ^ 2 = d ^ 2) &&
  decide (R.a12 ^ 2 + R.a22 ^ 2 + R.a32 ^ 2 = d ^ 2) &&
  decide (R.a13 ^ 2 + R.a23 ^ 2 + R.a33 ^ 2 = d ^ 2) &&
  decide (R.a11 * R.a12 + R.a21 * R.a22 + R.a31 * R.a32 = 0) &&
  decide (R.a11 * R.a13 + R.a21 * R.a23 + R.a31 * R.a33 = 0) &&
  decide (R.a12 * R.a13 + R.a22 * R.a23 + R.a32 * R.a33 = 0)

private lemma isOrthSim_of_isOrthSimB {R : IntMat3} {d : ℤ} (h : R.isOrthSimB d = true) :
    R.isOrthSim d := by
  simp only [IntMat3.isOrthSimB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Compact mod-12 residue representation of an `IntMat3` for fast kernel `decide`. -/
private structure Mod12Mat where
  m11 : ℕ
  m12 : ℕ
  m13 : ℕ
  m21 : ℕ
  m22 : ℕ
  m23 : ℕ
  m31 : ℕ
  m32 : ℕ
  m33 : ℕ

private def IntMat3.toMod12 (R : IntMat3) : Mod12Mat :=
  { m11 := (R.a11 % 12).toNat, m12 := (R.a12 % 12).toNat, m13 := (R.a13 % 12).toNat
    m21 := (R.a21 % 12).toNat, m22 := (R.a22 % 12).toNat, m23 := (R.a23 % 12).toNat
    m31 := (R.a31 % 12).toNat, m32 := (R.a32 % 12).toNat, m33 := (R.a33 % 12).toNat }

private def Mod12Mat.hitsNat (M : Mod12Mat) (a b c : ℕ) : Bool :=
  let s := (M.m11 * a + M.m12 * b + M.m13 * c) % 12
  let t := (M.m21 * a + M.m22 * b + M.m23 * c) % 12
  let u := (M.m31 * a + M.m32 * b + M.m33 * c) % 12
  ((s + 13 - t) % 6 == 0) && ((s + t + 27 - 2 * u) % 12 == 0) && ((s + t + u) % 6 == 0)

private lemma mod12_nat_eq (x : ℤ) : ((x % 12).toNat : ℤ) = x % 12 :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))

private lemma mod12_lin_eq (x1 x2 x3 s0 t0 u0 : ℤ) :
    (((x1 % 12).toNat * (s0 % 12).toNat +
      (x2 % 12).toNat * (t0 % 12).toNat +
      (x3 % 12).toNat * (u0 % 12).toNat) % 12 : ℤ) =
    (x1 * s0 + x2 * t0 + x3 * u0) % 12 := by
  have hcast :
      ((((x1 % 12).toNat * (s0 % 12).toNat +
        (x2 % 12).toNat * (t0 % 12).toNat +
        (x3 % 12).toNat * (u0 % 12).toNat) % 12 : ℕ) : ℤ) =
      ((x1 % 12) * (s0 % 12) + (x2 % 12) * (t0 % 12) + (x3 % 12) * (u0 % 12)) % 12 := by
    push_cast
    rw [mod12_nat_eq, mod12_nat_eq, mod12_nat_eq, mod12_nat_eq, mod12_nat_eq, mod12_nat_eq]
  simpa [Int.add_emod, Int.mul_emod] using hcast

private lemma hitsNat_sound (R : IntMat3) (s0 t0 u0 : ℤ)
    (h : R.toMod12.hitsNat (s0 % 12).toNat (t0 % 12).toNat (u0 % 12).toNat = true) :
    (6 : ℤ) ∣ R.s s0 t0 u0 - R.t s0 t0 u0 + 1 ∧
    (12 : ℤ) ∣ R.s s0 t0 u0 + R.t s0 t0 u0 - 2 * R.u s0 t0 u0 + 3 ∧
    (6 : ℤ) ∣ R.s s0 t0 u0 + R.t s0 t0 u0 + R.u s0 t0 u0 := by
  set sn : ℕ := ((R.a11 % 12).toNat * (s0 % 12).toNat + (R.a12 % 12).toNat * (t0 % 12).toNat + (R.a13 % 12).toNat * (u0 % 12).toNat) % 12
  set tn : ℕ := ((R.a21 % 12).toNat * (s0 % 12).toNat + (R.a22 % 12).toNat * (t0 % 12).toNat + (R.a23 % 12).toNat * (u0 % 12).toNat) % 12
  set un : ℕ := ((R.a31 % 12).toNat * (s0 % 12).toNat + (R.a32 % 12).toNat * (t0 % 12).toNat + (R.a33 % 12).toNat * (u0 % 12).toNat) % 12
  have hsn : (sn : ℤ) = R.s s0 t0 u0 % 12 := by simpa [sn, IntMat3.s] using mod12_lin_eq R.a11 R.a12 R.a13 s0 t0 u0
  have htn : (tn : ℤ) = R.t s0 t0 u0 % 12 := by simpa [tn, IntMat3.t] using mod12_lin_eq R.a21 R.a22 R.a23 s0 t0 u0
  have hun : (un : ℤ) = R.u s0 t0 u0 % 12 := by simpa [un, IntMat3.u] using mod12_lin_eq R.a31 R.a32 R.a33 s0 t0 u0
  have hsn_lt : sn < 12 := Nat.mod_lt _ (by norm_num)
  have htn_lt : tn < 12 := Nat.mod_lt _ (by norm_num)
  have hun_lt : un < 12 := Nat.mod_lt _ (by norm_num)
  simp only [Mod12Mat.hitsNat, IntMat3.toMod12, Bool.and_eq_true, beq_iff_eq] at h
  change ((sn + 13 - tn) % 6 = 0 ∧ (sn + tn + 27 - 2 * un) % 12 = 0) ∧ (sn + tn + un) % 6 = 0 at h
  omega

private def checkValidMats (d : ℤ) (r1 r2 r3 : ℤ × ℤ × ℤ) (L : List IntMat3) : Bool :=
  L.all fun R => R.isOrthSimB d && R.rayOk r1 && R.rayOk r2 && R.rayOk r3

private def checkMod12Cover (L : List IntMat3) : Bool :=
  let Lm := L.map IntMat3.toMod12
  (List.range 12).all fun a =>
    (List.range 12).all fun b =>
      (List.range 12).all fun c =>
        !((a * a + b * b + c * c) % 12 == 2) || Lm.any (fun M => M.hitsNat a b c)

private lemma exists_mat_of_checkMod12Cover {L : List IntMat3} (hcov : checkMod12Cover L = true)
    {s0 t0 u0 : ℤ} (hmod : (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 = 2) :
    ∃ R ∈ L, R.toMod12.hitsNat (s0 % 12).toNat (t0 % 12).toNat (u0 % 12).toNat = true := by
  let a := (s0 % 12).toNat
  let b := (t0 % 12).toNat
  let c := (u0 % 12).toNat
  have ha_lt : a < 12 := by have := Int.emod_lt_of_pos s0 (by norm_num : (0 : ℤ) < 12); have := Int.emod_nonneg s0 (by norm_num : (12 : ℤ) ≠ 0); omega
  have hb_lt : b < 12 := by have := Int.emod_lt_of_pos t0 (by norm_num : (0 : ℤ) < 12); have := Int.emod_nonneg t0 (by norm_num : (12 : ℤ) ≠ 0); omega
  have hc_lt : c < 12 := by have := Int.emod_lt_of_pos u0 (by norm_num : (0 : ℤ) < 12); have := Int.emod_nonneg u0 (by norm_num : (12 : ℤ) ≠ 0); omega
  have habc : (a * a + b * b + c * c) % 12 = 2 := by
    have hz : (((a * a + b * b + c * c) % 12 : ℕ) : ℤ) = (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 := by
      push_cast
      have ha_e : (a : ℤ) = s0 % 12 := mod12_nat_eq s0
      have hb_e : (b : ℤ) = t0 % 12 := mod12_nat_eq t0
      have hc_e : (c : ℤ) = u0 % 12 := mod12_nat_eq u0
      rw [ha_e, hb_e, hc_e]
      have : (s0 % 12 * (s0 % 12) + t0 % 12 * (t0 % 12) + u0 % 12 * (u0 % 12)) % 12 =
          (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 := by
        simp [sq, Int.add_emod, Int.mul_emod]
      exact this
    rw [hmod] at hz
    exact_mod_cast hz
  simp only [checkMod12Cover, List.all_eq_true, List.mem_range] at hcov
  have h1 := hcov a ha_lt b hb_lt c hc_lt
  simp only [habc, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_map] at h1
  obtain ⟨M, ⟨R, hRmem, rfl⟩, hhit⟩ := h1
  exact ⟨R, hRmem, hhit⟩

/-- Verified 22-matrix 0-split Weyl-to-octant cover for `d = 49` (`m = 3`, `n = 2401k + 400`). -/
private def mats49 : List IntMat3 :=
  [ ⟨24, 41, 12, 23, -24, 36, -36, 12, 31⟩,
    ⟨31, 36, 12, 12, -24, 41, -36, 23, 24⟩,
    ⟨33, 36, 4, 4, -9, 48, -36, 32, 9⟩,
    ⟨36, 32, 9, 33, -36, -4, -4, -9, 48⟩,
    ⟨36, 24, 23, 31, -12, -36, -12, 41, -24⟩,
    ⟨40, 24, 15, -15, 40, -24, -24, 15, 40⟩,
    ⟨41, 12, 24, 12, 31, -36, -24, 36, 23⟩,
    ⟨36, 12, 31, 23, 24, -36, -24, 41, 12⟩,
    ⟨36, 23, 24, 12, 24, -41, -31, 36, 12⟩,
    ⟨36, 33, 4, 32, -36, 9, 9, -4, -48⟩,
    ⟨36, 31, -12, 24, -12, 41, -23, 36, 24⟩,
    ⟨36, 32, 9, 4, 9, -48, -33, 36, 4⟩,
    ⟨36, 31, 12, 23, -36, 24, 24, -12, -41⟩,
    ⟨36, 31, 12, 24, -12, -41, -23, 36, -24⟩,
    ⟨48, 9, 4, 4, -36, 33, 9, -32, -36⟩,
    ⟨36, 32, 9, 33, -36, -4, 4, 9, -48⟩,
    ⟨48, 9, 4, -9, 32, 36, 4, -36, 33⟩,
    ⟨36, 31, -12, 24, -12, 41, 23, -36, -24⟩,
    ⟨41, 24, 12, -24, 23, 36, -12, 36, -31⟩,
    ⟨41, 24, 12, -12, 36, -31, -24, 23, 36⟩,
    ⟨48, 9, -4, 9, -32, 36, 4, -36, -33⟩,
    ⟨49, 0, 0, 0, 49, 0, 0, 0, -49⟩ ]

/-- Verified 19-matrix half-chamber A cover (`s0 - t0 ≥ t0 - u0`) for `d = 35`. -/
private def mats35A : List IntMat3 :=
  [ ⟨18, 30, 1, 15, -10, 30, -26, 15, 18⟩,
    ⟨26, 15, 18, 18, -30, -1, -15, -10, 30⟩,
    ⟨26, 18, 15, 15, -30, 10, -18, 1, 30⟩,
    ⟨26, 18, 15, 18, -1, -30, 15, -30, 10⟩,
    ⟨30, 1, 18, 10, -30, -15, -15, -18, 26⟩,
    ⟨30, 17, 6, -10, 6, 33, -15, 30, -10⟩,
    ⟨26, 15, 18, 15, 10, -30, 18, -30, -1⟩,
    ⟨30, -6, 17, 10, 33, -6, 15, -10, -30⟩,
    ⟨30, 15, 10, 6, 10, -33, 17, -30, -6⟩,
    ⟨33, 6, 10, 6, 17, -30, 10, -30, -15⟩,
    ⟨30, 1, 18, 15, 18, -26, 10, -30, -15⟩,
    ⟨30, 6, 17, 15, 10, -30, 10, -33, -6⟩,
    ⟨30, 10, 15, -17, 6, 30, -6, 33, -10⟩,
    ⟨30, 15, 10, -17, 30, 6, 6, 10, -33⟩,
    ⟨33, 10, 6, 6, -30, 17, 10, -15, -30⟩,
    ⟨30, -1, 18, 10, 30, -15, 15, -18, -26⟩,
    ⟨30, 17, -6, 10, -6, 33, -15, 30, 10⟩,
    ⟨30, 18, 1, 15, -26, 18, 10, -15, -30⟩,
    ⟨33, 6, 10, 10, -30, -15, 6, 17, -30⟩ ]

/-- Verified 17-matrix half-chamber B cover (`t0 - u0 ≥ s0 - t0`) for `d = 35`. -/
private def mats35B : List IntMat3 :=
  [ ⟨6, 30, 17, 10, 15, -30, -33, 10, -6⟩,
    ⟨6, 33, 10, 17, 6, -30, -30, 10, -15⟩,
    ⟨15, 26, 18, 10, 15, -30, -30, 18, -1⟩,
    ⟨15, 26, 18, 30, -18, 1, 10, 15, -30⟩,
    ⟨15, 30, 10, 18, 1, -30, -26, 18, -15⟩,
    ⟨26, 15, 18, -15, -10, 30, 18, -30, -1⟩,
    ⟨26, 18, 15, -15, 30, -10, -18, 1, 30⟩,
    ⟨30, 10, 15, -6, 33, -10, -17, 6, 30⟩,
    ⟨15, 30, 10, 26, -18, 15, 18, 1, -30⟩,
    ⟨17, 30, -6, -6, 10, 33, -30, 15, -10⟩,
    ⟨17, 30, 6, 30, -15, -10, -6, 10, -33⟩,
    ⟨18, 26, 15, -1, 18, -30, -30, 15, 10⟩,
    ⟨30, 10, 15, -17, 6, 30, 6, -33, 10⟩,
    ⟨30, 15, 10, -17, 30, 6, -6, -10, 33⟩,
    ⟨17, 30, 6, -6, 10, -33, -30, 15, 10⟩,
    ⟨18, 30, 1, -15, 10, -30, -26, 15, 18⟩,
    ⟨18, 30, 1, 15, -10, 30, 26, -15, -18⟩ ]

private lemma mats49_valid : checkValidMats 49 (1, 0, 0) (1, 1, 0) (1, 1, 1) mats49 = true := by decide
private lemma mats49_cover : checkMod12Cover mats49 = true := by decide

private lemma mats35A_valid : checkValidMats 35 (1, 0, 0) (2, 1, 0) (1, 1, 1) mats35A = true := by decide
private lemma mats35A_cover : checkMod12Cover mats35A = true := by decide

private lemma mats35B_valid : checkValidMats 35 (2, 1, 0) (1, 1, 0) (1, 1, 1) mats35B = true := by decide
private lemma mats35B_cover : checkMod12Cover mats35B = true := by decide

private lemma cone_nonneg_of_combo {R : IntMat3} {c1 c2 c3 : ℤ}
    {r1 r2 r3 : ℤ × ℤ × ℤ} {s0 t0 u0 : ℤ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hs0 : s0 = c1 * r1.1 + c2 * r2.1 + c3 * r3.1)
    (ht0 : t0 = c1 * r1.2.1 + c2 * r2.2.1 + c3 * r3.2.1)
    (hu0 : u0 = c1 * r1.2.2 + c2 * r2.2.2 + c3 * r3.2.2)
    (hr1 : R.rayOk r1 = true) (hr2 : R.rayOk r2 = true) (hr3 : R.rayOk r3 = true) :
    0 ≤ R.s s0 t0 u0 - R.t s0 t0 u0 + 1 ∧
    0 ≤ R.s s0 t0 u0 + R.t s0 t0 u0 - 2 * R.u s0 t0 u0 + 3 ∧
    0 ≤ R.s s0 t0 u0 + R.t s0 t0 u0 + R.u s0 t0 u0 := by
  obtain ⟨h1a, h1b, h1c⟩ := rayOk_sound hr1
  obtain ⟨h2a, h2b, h2c⟩ := rayOk_sound hr2
  obtain ⟨h3a, h3b, h3c⟩ := rayOk_sound hr3
  have hs_eq : R.s s0 t0 u0 = c1 * R.s r1.1 r1.2.1 r1.2.2 + c2 * R.s r2.1 r2.2.1 r2.2.2 + c3 * R.s r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.s, hs0, ht0, hu0]; ring
  have ht_eq : R.t s0 t0 u0 = c1 * R.t r1.1 r1.2.1 r1.2.2 + c2 * R.t r2.1 r2.2.1 r2.2.2 + c3 * R.t r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.t, hs0, ht0, hu0]; ring
  have hu_eq : R.u s0 t0 u0 = c1 * R.u r1.1 r1.2.1 r1.2.2 + c2 * R.u r2.1 r2.2.1 r2.2.2 + c3 * R.u r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.u, hs0, ht0, hu0]; ring
  rw [hs_eq, ht_eq, hu_eq]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Unconditional Positive-Density Arithmetic Progression for `m = 3` (`d = 49`, 0-split)**:
For every `k : ℕ`, `Conjecture4At 3 (2401 * k + 400)` holds (asymptotic density `1/2401`). -/
theorem conjecture4_m3_pos_density_49 (k : ℕ) : Conjecture4At 3 (2401 * k + 400) := by
  obtain ⟨s', t', u', hstu'⟩ := sum_three_squares_of_two_mul_odd (6 * k + 1) (by omega)
  obtain ⟨s0, t0, u0, hst, htu, hu0, hnorm⟩ := weyl_sort s' t' u'
  have hsphere0 : s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = 2 * (6 * (k : ℤ) + 1) := by
    have hc : (2 * ((6 * k + 1 : ℕ) : ℤ)) = 2 * (6 * (k : ℤ) + 1) := by push_cast; ring
    linarith
  obtain ⟨R, hRmem, hhit⟩ := exists_mat_of_checkMod12Cover mats49_cover (by omega : (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 = 2)
  have hval := List.all_eq_true.mp mats49_valid R hRmem
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨hRorthB, hr1⟩, hr2⟩, hr3⟩
  have hRorth : R.isOrthSim 49 := isOrthSim_of_isOrthSimB hRorthB
  have hnormR : (R.s s0 t0 u0) ^ 2 + (R.t s0 t0 u0) ^ 2 + (R.u s0 t0 u0) ^ 2 =
      2 * (6 * ((2401 * k + 400 : ℕ) : ℤ) + 1) := by
    rw [euler_rot_norm_sq R 49 s0 t0 u0 hRorth, hsphere0]; push_cast; ring
  obtain ⟨hm1, hm2, hm3⟩ := hitsNat_sound R s0 t0 u0 hhit
  obtain ⟨hn1, hn2, hn3⟩ := cone_nonneg_of_combo (s0 := s0) (t0 := t0) (u0 := u0)
    (c1 := s0 - t0) (c2 := t0 - u0) (c3 := u0)
    (by omega) (by omega) (by omega) (by dsimp only; ring) (by dsimp only; ring) (by dsimp only; ring) hr1 hr2 hr3
  exact m3_of_orthogonal_cone (2401 * k + 400) (R.s s0 t0 u0) (R.t s0 t0 u0) (R.u s0 t0 u0)
    hnormR hm1 hn1 hm2 hn2 hm3 hn3

/-- **Unconditional Positive-Density Arithmetic Progression for `m = 3` (`d = 35`, 2-way split)**:
For every `k : ℕ`, `Conjecture4At 3 (1225 * k + 204)` holds (asymptotic density `1/1225`). -/
theorem conjecture4_m3_pos_density_35 (k : ℕ) : Conjecture4At 3 (1225 * k + 204) := by
  obtain ⟨s', t', u', hstu'⟩ := sum_three_squares_of_two_mul_odd (6 * k + 1) (by omega)
  obtain ⟨s0, t0, u0, hst, htu, hu0, hnorm⟩ := weyl_sort s' t' u'
  have hsphere0 : s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = 2 * (6 * (k : ℤ) + 1) := by
    have hc : (2 * ((6 * k + 1 : ℕ) : ℤ)) = 2 * (6 * (k : ℤ) + 1) := by push_cast; ring
    linarith
  have hmod12 : (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 = 2 := by omega
  by_cases hhalf : t0 - u0 ≤ s0 - t0
  · obtain ⟨R, hRmem, hhit⟩ := exists_mat_of_checkMod12Cover mats35A_cover hmod12
    have hval := List.all_eq_true.mp mats35A_valid R hRmem
    simp only [Bool.and_eq_true] at hval
    rcases hval with ⟨⟨⟨hRorthB, hr1⟩, hr2⟩, hr3⟩
    have hRorth : R.isOrthSim 35 := isOrthSim_of_isOrthSimB hRorthB
    have hnormR : (R.s s0 t0 u0) ^ 2 + (R.t s0 t0 u0) ^ 2 + (R.u s0 t0 u0) ^ 2 =
        2 * (6 * ((1225 * k + 204 : ℕ) : ℤ) + 1) := by
      rw [euler_rot_norm_sq R 35 s0 t0 u0 hRorth, hsphere0]; push_cast; ring
    obtain ⟨hm1, hm2, hm3⟩ := hitsNat_sound R s0 t0 u0 hhit
    obtain ⟨hn1, hn2, hn3⟩ := cone_nonneg_of_combo (s0 := s0) (t0 := t0) (u0 := u0)
      (c1 := s0 - 2 * t0 + u0) (c2 := t0 - u0) (c3 := u0)
      (by omega) (by omega) (by omega) (by dsimp only; ring) (by dsimp only; ring) (by dsimp only; ring) hr1 hr2 hr3
    exact m3_of_orthogonal_cone (1225 * k + 204) (R.s s0 t0 u0) (R.t s0 t0 u0) (R.u s0 t0 u0)
      hnormR hm1 hn1 hm2 hn2 hm3 hn3
  · obtain ⟨R, hRmem, hhit⟩ := exists_mat_of_checkMod12Cover mats35B_cover hmod12
    have hval := List.all_eq_true.mp mats35B_valid R hRmem
    simp only [Bool.and_eq_true] at hval
    rcases hval with ⟨⟨⟨hRorthB, hr1⟩, hr2⟩, hr3⟩
    have hRorth : R.isOrthSim 35 := isOrthSim_of_isOrthSimB hRorthB
    have hnormR : (R.s s0 t0 u0) ^ 2 + (R.t s0 t0 u0) ^ 2 + (R.u s0 t0 u0) ^ 2 =
        2 * (6 * ((1225 * k + 204 : ℕ) : ℤ) + 1) := by
      rw [euler_rot_norm_sq R 35 s0 t0 u0 hRorth, hsphere0]; push_cast; ring
    obtain ⟨hm1, hm2, hm3⟩ := hitsNat_sound R s0 t0 u0 hhit
    obtain ⟨hn1, hn2, hn3⟩ := cone_nonneg_of_combo (s0 := s0) (t0 := t0) (u0 := u0)
      (c1 := s0 - t0) (c2 := 2 * t0 - s0 - u0) (c3 := u0)
      (by omega) (by omega) (by omega) (by dsimp only; ring) (by dsimp only; ring) (by dsimp only; ring) hr1 hr2 hr3
    exact m3_of_orthogonal_cone (1225 * k + 204) (R.s s0 t0 u0) (R.t s0 t0 u0) (R.u s0 t0 u0)
      hnormR hm1 hn1 hm2 hn2 hm3 hn3

/-- Corollary for `OeisA160324.conjecture2` at `m = 3` (`n = 2401k + 400`). -/
theorem conjecture2_m3_pos_density_49 (k : ℕ) : Conjecture2At 3 (2401 * k + 400) :=
  conjecture2At_of_conjecture4At 3 (2401 * k + 400) (by omega) (conjecture4_m3_pos_density_49 k)

/-- Corollary for `OeisA160324.conjecture2` at `m = 3` (`n = 1225k + 204`). -/
theorem conjecture2_m3_pos_density_35 (k : ℕ) : Conjecture2At 3 (1225 * k + 204) :=
  conjecture2At_of_conjecture4At 3 (1225 * k + 204) (by omega) (conjecture4_m3_pos_density_35 k)

/- Part 3: General `m ≥ 4` Remainder-Window Forced Square Divisors -/

/-- Constant term `C_m` matching `weighted_three_squares_int` in `OeisA160324_Target1.lean`. -/
def weightedThreeSqConst (m : ℕ) : ℤ :=
  let a : ℤ := (m : ℤ) - 1
  let b : ℤ := (m : ℤ)
  let c : ℤ := (m : ℤ) + 1
  b * c * (a - 2) ^ 2 + a * c * (b - 2) ^ 2 + a * b * (c - 2) ^ 2

/-- **Forced Square-Divisor Remainder Lemma**: for any odd `d` coprime to `(m - 1)m(m + 1)`
with `m ≥ d² + 2`, every `n : ℕ` admits a valid remainder `r ≤ m - 3` such that
`d² ∣ 8(m - 1)m(m + 1)(n - r) + C_m`. -/
theorem exists_remainder_dvd_sq (m d n : ℕ) (_hm : 3 ≤ m) (hd_odd : d % 2 = 1)
    (hcop : Nat.Coprime d ((m - 1) * m * (m + 1))) (hm_ge : d ^ 2 + 2 ≤ m) :
    ∃ r : ℕ, r ≤ m - 3 ∧
      (d ^ 2 : ℤ) ∣ 8 * (((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1)) * ((n : ℤ) - (r : ℤ)) +
        weightedThreeSqConst m := by
  have hd_pos : 0 < d := by omega
  have hcop_2d : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2; have : d % 2 = 0 := Nat.mod_eq_zero_of_dvd h2; omega)
  have hcop_8 : Nat.Coprime d 8 := by simpa using hcop_2d.pow_right 3
  have hcop_prod : Nat.Coprime (d ^ 2) (8 * ((m - 1) * m * (m + 1))) :=
    (hcop_8.mul_right hcop).pow_left 2
  have hcop_z : IsCoprime (d ^ 2 : ℤ) (8 * (((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1))) := by
    have hcast : ((8 * ((m - 1) * m * (m + 1)) : ℕ) : ℤ) =
        8 * (((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1)) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
    simpa [hcast] using Nat.isCoprime_iff_coprime.mpr hcop_prod
  obtain ⟨v, u, huv⟩ := hcop_z
  let target : ℤ := (n : ℤ) + u * weightedThreeSqConst m
  let r_z : ℤ := target % (d ^ 2 : ℤ)
  have hd2_pos : (0 : ℤ) < (d ^ 2 : ℤ) := by positivity
  have hr_nn : 0 ≤ r_z := Int.emod_nonneg target (ne_of_gt hd2_pos)
  have hr_lt : r_z < (d ^ 2 : ℤ) := Int.emod_lt_of_pos target hd2_pos
  let r : ℕ := r_z.toNat
  have hr_eq : (r : ℤ) = r_z := Int.toNat_of_nonneg hr_nn
  have hr_le : r ≤ m - 3 := by
    have : r < d ^ 2 := by exact_mod_cast (by rwa [hr_eq] : (r : ℤ) < (d ^ 2 : ℤ))
    omega
  refine ⟨r, hr_le, ?_⟩
  let A : ℤ := 8 * (((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1))
  let q : ℤ := target / (d ^ 2 : ℤ)
  have hdiv : target = (d ^ 2 : ℤ) * q + r_z := (Int.mul_ediv_add_emod target (d ^ 2 : ℤ)).symm
  refine ⟨A * q + v * weightedThreeSqConst m, ?_⟩
  change A * ((n : ℤ) - (r : ℤ)) + weightedThreeSqConst m =
    (d ^ 2 : ℤ) * (A * q + v * weightedThreeSqConst m)
  rw [hr_eq]
  linear_combination A * hdiv + weightedThreeSqConst m * huv.symm

/- Part 4: Polygonal Buffer-Squaring Engine for `conjecture2` (`Ω(m⁵)` & `Ω(m^(2^t + 1))`) -/

/-- `conjecture4` with `t` reserved slack slots (`r ≤ m - 3 - t`). -/
def Conjecture4SlackAt (m t n : ℕ) : Prop :=
  ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 - t ∧
    n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r

/-- `conjecture2` where coordinates in `[a, b)` are constrained to zero (available for sliding). -/
def Conjecture2WindowFree (m a b n : ℕ) : Prop :=
  ∃ x : Fin m → ℕ,
    (∀ i : Fin m, a ≤ i.val → i.val < b → x i = 0) ∧
    n = ∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (x i)

private lemma conjecture2At_of_windowFree {m a b n : ℕ} (h : Conjecture2WindowFree m a b n) :
    Conjecture2At m n := by
  rcases h with ⟨x, _, hn⟩
  exact ⟨x, hn⟩

private lemma conjecture2WindowFree_of_slack (m t n : ℕ) (hmt : 3 + t ≤ m)
    (h : Conjecture4SlackAt m t n) : Conjecture2WindowFree m 3 (3 + t) n := by
  rcases h with ⟨x1, x2, x3, r, hr, hn⟩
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
      rw [show 3 + t = 3 + t from rfl, Finset.sum_range_add]
      have h012 : ∑ k ∈ Finset.range 3, f k =
          polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 := by
        simp [Finset.sum_range_succ, f, g]
      have hzero : ∑ k ∈ Finset.range t, f (3 + k) = 0 :=
        Finset.sum_eq_zero (fun k hk => by
          have hk_lt : k < t := Finset.mem_range.mp hk
          simp [f, g, show 3 + k ≠ 1 by omega, show 3 + k ≠ 2 by omega, show 3 + k < 3 + t by omega])
      rw [h012, hzero, add_zero]
    have hones : ∑ k ∈ Finset.range r, f (3 + t + k) = r := by
      calc ∑ k ∈ Finset.range r, f (3 + t + k)
          = ∑ _k ∈ Finset.range r, 1 := Finset.sum_congr rfl (fun k hk => by
              have hk_lt : k < r := Finset.mem_range.mp hk
              simp [f, g, show 3 + t + k ≠ 1 by omega, show 3 + t + k ≠ 2 by omega,
                show ¬ (3 + t + k < 3 + t) by omega, show 3 + t + k < 3 + t + r by omega])
        _ = r := by simp
    have htail : ∑ k ∈ Finset.range (m - (3 + t) - r), f (3 + t + r + k) = 0 :=
      Finset.sum_eq_zero (fun k _ => by
        simp [f, g, show 3 + t + r + k ≠ 1 by omega, show 3 + t + r + k ≠ 2 by omega,
          show ¬ (3 + t + r + k < 3 + t) by omega, show ¬ (3 + t + r + k < 3 + t + r) by omega])
    rw [hhead, hones, htail, add_zero]
    exact hn

private lemma conjecture2WindowFree_add (m a b v n' : ℕ) (hab : a < b) (hbm : b ≤ m)
    (h : Conjecture2WindowFree m a b n') :
    Conjecture2WindowFree m (a + 1) b (polygonalNumber (m + a + 1) v + n') := by
  rcases h with ⟨x, hfree, hn'⟩
  let idx : Fin m := ⟨a, by omega⟩
  let x' : Fin m → ℕ := Function.update x idx v
  refine ⟨x', ?_, ?_⟩
  · intro i hi_lo hi_hi
    have hne : i ≠ idx := fun heq => by
      have : i.val = a := congr_arg Fin.val heq
      omega
    simp only [x', Function.update_of_ne hne]
    exact hfree i (by omega) hi_hi
  · have hx_idx : x idx = 0 := hfree idx le_rfl hab
    have hsum_upd :
        (∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (x' i)) =
        polygonalNumber (m + a + 1) v + ∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (x i) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin m => polygonalNumber (m + (i : ℕ) + 1) (x' i)) (Finset.mem_univ idx)
      have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin m => polygonalNumber (m + (i : ℕ) + 1) (x i)) (Finset.mem_univ idx)
      have herase :
          ∑ i ∈ Finset.univ.erase idx, polygonalNumber (m + (i : ℕ) + 1) (x' i) =
          ∑ i ∈ Finset.univ.erase idx, polygonalNumber (m + (i : ℕ) + 1) (x i) :=
        Finset.sum_congr rfl (fun i hi => by
          have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
          simp [x', Function.update_of_ne hne])
      have hval_old : polygonalNumber (m + (idx : ℕ) + 1) (x idx) = 0 := by
        rw [hx_idx, polygonalNumber_zero]
      have hval_new : polygonalNumber (m + (idx : ℕ) + 1) (x' idx) = polygonalNumber (m + a + 1) v := by
        simp [x', idx]
      omega
    rw [hsum_upd, hn']

private lemma poly_step' (k x : ℕ) (_hk : 2 ≤ k) :
    polygonalNumber k (x + 1) = polygonalNumber k x + (k - 2) * x + 1 := by
  have ht : tri (x + 1) = tri x + x := by
    have h1 := two_mul_tri (x + 1)
    have h2 := two_mul_tri x
    cases x with
    | zero => simp [tri]
    | succ j =>
      have hmul : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
      have h1' : 2 * tri (j + 1 + 1) = (j + 1 + 1) * (j + 1) := by simpa using h1
      have h2' : 2 * tri (j + 1) = (j + 1) * j := by simpa using h2
      omega
  simp only [polygonalNumber_eq_tri, ht]; ring

/-- **Generic Polygonal Buffer-Squaring Step (`conjecture2_buffer_extend`)**:
Given contiguous `Conjecture2WindowFree m a b` coverage on `[L, U]` (`a < b ≤ m`),
sliding the `(m + a + 1)`-gonal summand extends coverage to `[L, p_{m+a+1}(X) + U]`
with `Conjecture2WindowFree m (a + 1) b`, squaring the buffer width (`U_next ≈ U² / (2m)`). -/
theorem conjecture2_buffer_extend (m a b L U X : ℕ) (hm : 2 ≤ m) (hab : a < b) (hbm : b ≤ m)
    (hLU : L ≤ U) (hstep : (m + a - 1) * (X - 1) + 1 ≤ U - L)
    (hcov : ∀ n', L ≤ n' → n' ≤ U → Conjecture2WindowFree m a b n') :
    ∀ n, L ≤ n → n ≤ polygonalNumber (m + a + 1) X + U → Conjecture2WindowFree m (a + 1) b n := by
  intro n hlo hhi
  let P : ℕ → Prop := fun x => polygonalNumber (m + a + 1) x + L ≤ n
  have hP0 : P 0 := by dsimp only [P]; simp only [polygonalNumber_zero, zero_add]; exact hlo
  let x := Nat.findGreatest P X
  have hPx : P x := Nat.findGreatest_spec (Nat.zero_le X) hP0
  have hx_le : x ≤ X := Nat.findGreatest_le X
  have hrem_lo : L ≤ n - polygonalNumber (m + a + 1) x := by dsimp only [P] at hPx; omega
  have hrem_hi : n - polygonalNumber (m + a + 1) x ≤ U := by
    by_cases htop : x = X
    · rw [htop] at hrem_lo ⊢; omega
    · have hsucc_le : x + 1 ≤ X := by omega
      have hnot : ¬ P (x + 1) := Nat.findGreatest_is_greatest (by omega) hsucc_le
      dsimp only [P] at hnot
      have hst := poly_step' (m + a + 1) x (by omega)
      have hsub : m + a + 1 - 2 = m + a - 1 := by omega
      rw [hsub] at hst
      have hmul : (m + a - 1) * x ≤ (m + a - 1) * (X - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  have hw := conjecture2WindowFree_add m a b x (n - polygonalNumber (m + a + 1) x) hab hbm
    (hcov _ hrem_lo hrem_hi)
  have heq : polygonalNumber (m + a + 1) x + (n - polygonalNumber (m + a + 1) x) = n := by
    dsimp only [P] at hPx; omega
  rwa [heq] at hw

/- Generalized 4-permutation Slack Covering (`r ≤ m - 3 - t`) -/

private lemma tri_mono'' {x y : ℕ} (h : x ≤ y) : tri x ≤ tri y := by
  have h1 := two_mul_tri x
  have h2 := two_mul_tri y
  have h3 : x * (x - 1) ≤ y * (y - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

private lemma tri_succ'' (x : ℕ) : tri (x + 1) = tri x + x := by
  have h1 := two_mul_tri (x + 1)
  have h2 := two_mul_tri x
  cases x with
  | zero => simp [tri]
  | succ k =>
    have h1' : 2 * tri (k + 1 + 1) = (k + 1 + 1) * (k + 1) := by simpa using h1
    have h2' : 2 * tri (k + 1) = (k + 1) * k := by simpa using h2
    have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    omega

private lemma two_mul_tri_int'' (x : ℕ) : (2 : ℤ) * (tri x : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  have h := two_mul_tri x
  cases x with
  | zero => simp [tri]
  | succ k =>
    have hc : ((2 * tri (k + 1) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hc ⊢; linarith

private lemma covers_slack_tri (m t x1 x2 x3 v n : ℕ) (hm : 1 ≤ m)
    (hv : (m - 1) * (tri x1 + tri x2 + tri x3) + (tri x2 + 2 * tri x3) + (x1 + x2 + x3) = v)
    (hlo : v ≤ n) (hhi : n ≤ v + (m - 3 - t)) :
    Conjecture4SlackAt m t n := by
  have heq : polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 = v := by
    rw [three_polygonal_decomp m x1 x2 x3 hm, hv]
  exact ⟨x1, x2, x3, n - v, by omega, by rw [heq]; omega⟩

private lemma stitch_slack {m t lo mid1 mid2 hi : ℕ}
    (h1 : ∀ n, lo ≤ n → n ≤ mid1 + (m - 3 - t) → Conjecture4SlackAt m t n)
    (h2 : ∀ n, mid2 ≤ n → n ≤ hi + (m - 3 - t) → Conjecture4SlackAt m t n)
    (hstep : mid2 ≤ mid1 + (m - 2 - t)) (hmt : 3 + t ≤ m) :
    ∀ n, lo ≤ n → n ≤ hi + (m - 3 - t) → Conjecture4SlackAt m t n := by
  intro n hlo hhi
  by_cases hn : n ≤ mid1 + (m - 3 - t)
  · exact h1 n hlo hn
  · exact h2 n (by omega) hhi

private lemma perm_slack_zero_flips (m t c b a : ℕ) (hmt : 4 + t ≤ m) :
    ∀ n,
      (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a) ≤ n →
      n ≤ (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a) + zCount a b c + (m - 3 - t) →
      Conjecture4SlackAt m t n := by
  let base := (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a)
  let bump (k : ℕ) : ℕ := if k = 0 then 1 else k
  have htri_bump : ∀ k : ℕ, tri (bump k) = tri k := by
    intro k; by_cases hk : k = 0 <;> simp [bump, hk, tri]
  have hval_bump : ∀ k : ℕ, bump k = k + (if k = 0 then 1 else 0) := by
    intro k; by_cases hk : k = 0 <;> simp [bump, hk]
  have h0 : ∀ n, base ≤ n → n ≤ base + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri m t c b a base n (by omega) rfl hlo hhi
  have h1 : ∀ n, base + (if c = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri m t (bump c) b a (base + (if c = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, hval_bump c]; dsimp only [base]; omega) hlo hhi
  have h2 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri m t (bump c) (bump b) a
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, htri_bump b, hval_bump c, hval_bump b]; dsimp only [base]; omega) hlo hhi
  have h3 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) + (m - 3 - t) →
      Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri m t (bump c) (bump b) (bump a)
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, htri_bump b, htri_bump a, hval_bump c, hval_bump b, hval_bump a]; dsimp only [base]; omega) hlo hhi
  have h01 := stitch_slack h0 h1 (by split_ifs <;> omega) (by omega)
  have h02 := stitch_slack h01 h2 (by split_ifs <;> omega) (by omega)
  have h03 := stitch_slack h02 h3 (by split_ifs <;> omega) (by omega)
  intro n hlo hhi
  have hzc : zCount a b c =
      (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) := by
    unfold zCount; omega
  exact h03 n hlo (by omega)

private lemma canonical_covers_slack_of_spread_le (m t a b c : ℕ) (hmt : 4 + t ≤ m)
    (hcan : Canonical a b c) (hspread : tri a - tri c ≤ m - 2 - t) :
    ∀ n, Bmin m a b c ≤ n → n ≤ Bmax m a b c + (m - 3 - t) → Conjecture4SlackAt m t n := by
  have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono'' hcan.2.1, tri_mono'' hcan.1⟩
  let Q := tri a + tri b + tri c
  let S := a + b + c
  have h_abc : ∀ n, (m - 1) * Q + (tri b + 2 * tri c) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri c) + S + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri m t a b c _ n (by omega) rfl hlo hhi
  have h_acb : ∀ n, (m - 1) * Q + (tri c + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri c + 2 * tri b) + S + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri m t a c b _ n (by omega) (by
      have h1 : tri a + tri c + tri b = Q := by omega
      have h2 : a + c + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cab : ∀ n, (m - 1) * Q + (tri a + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri a + 2 * tri b) + S + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri m t c a b _ n (by omega) (by
      have h1 : tri c + tri a + tri b = Q := by omega
      have h2 : c + a + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cba : ∀ n, (m - 1) * Q + (tri b + 2 * tri a) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri a) + S + zCount a b c + (m - 3 - t) → Conjecture4SlackAt m t n := by
    intro n hlo hhi
    have h1 : tri c + tri b + tri a = Q := by omega
    have h2 : c + b + a = S := by omega
    exact perm_slack_zero_flips m t c b a hmt n (by rw [h1, h2]; exact hlo) (by rw [h1, h2]; exact hhi)
  have h12 := stitch_slack h_abc h_acb (by omega) (by omega)
  have h13 := stitch_slack h12 h_cab (by omega) (by omega)
  have h14 := stitch_slack h13 h_cba (by omega) (by omega)
  intro n hlo hhi
  exact h14 n (by simpa [Bmin, Q, S] using hlo) (by simpa [Bmax, Q, S] using hhi)

private lemma f_sq_lower'' (a b c : ℕ) (hcan : Canonical a b c) :
    let Q : ℤ := (tri a : ℤ) + (tri b : ℤ) + (tri c : ℤ)
    let f : ℤ := ((tri a : ℤ) - (tri c : ℤ)) + (a + b + c : ℤ) + (zCount a b c : ℤ)
    24 * Q + 9 ≤ (2 * f - 3) ^ 2 := by
  dsimp only
  have h1 := two_mul_tri_int'' a
  have h2 := two_mul_tri_int'' b
  have h3 := two_mul_tri_int'' c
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
    have hd2 : 2 * ((tri a : ℤ) - (tri c : ℤ)) = ((a : ℤ) - c) * ((a : ℤ) + c - 1) := by linarith
    have hd_lb : 3 * ((a : ℤ) - c) ≤ 2 * ((tri a : ℤ) - (tri c : ℤ)) := by nlinarith
    have hquad : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - a * c ≤ ((a : ℤ) - c) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hcb)]
    nlinarith [sq_nonneg ((a : ℤ) - c), mul_nonneg (sub_nonneg.mpr (le_trans hcb hba)) hz]

private lemma g_sq_upper'' (a b c : ℕ) :
    let Q : ℤ := (tri a : ℤ) + (tri b : ℤ) + (tri c : ℤ)
    let S : ℤ := (a : ℤ) + (b : ℤ) + (c : ℤ)
    (2 * S - 3) ^ 2 ≤ 24 * Q + 9 := by
  dsimp only
  have h1 := two_mul_tri_int'' a
  have h2 := two_mul_tri_int'' b
  have h3 := two_mul_tri_int'' c
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((a : ℤ) - c)]

private lemma caseB_bound'' {Q S' f : ℤ}
    (hS'6 : 6 ≤ S')
    (hfsq : 24 * Q + 9 ≤ (2 * f - 3) ^ 2)
    (hgsq : (2 * S' - 3) ^ 2 ≤ 24 * (Q + 1) + 9)
    (hf_nn : 0 ≤ 2 * f - 3) : S' ≤ f := by
  have hlt : (2 * S' - 5) ^ 2 < (2 * f - 3) ^ 2 := by nlinarith
  by_contra h
  have hle : 2 * f - 3 ≤ 2 * S' - 5 := by omega
  have hsq : (2 * f - 3) ^ 2 ≤ (2 * S' - 5) ^ 2 := by nlinarith
  linarith

private lemma flat_case_slack_bound {t a b c a' : ℕ}
    (hcan : Canonical a b c)
    (ha'_ge : 4 * t + 10 ≤ a')
    (hQ_3 : tri a + tri b + tri c + 1 = 3 * tri a') :
    3 * a' + 2 + t ≤ (tri a - tri c) + (a + b + c) + zCount a b c := by
  have hta_ge : tri c ≤ tri a := tri_mono'' (le_trans hcan.2.1 hcan.1)
  have hstep_pred : tri a' = tri (a' - 1) + (a' - 1) := by
    have h := tri_succ'' (a' - 1)
    have hnat : a' - 1 + 1 = a' := by omega
    rwa [hnat] at h
  have ha_ge : a' + 1 ≤ a := by
    by_contra hlt; push Not at hlt
    have h1 : tri a ≤ tri a' := tri_mono'' (by omega)
    by_cases hba_eq : b = a'
    · have hb_eq : tri b = tri a' := by rw [hba_eq]
      have hc_lt : c ≤ a' - 1 := by
        by_contra hcge; push Not at hcge
        have h3 : tri a' ≤ tri c := tri_mono'' (by omega)
        omega
      have h3 : tri c ≤ tri (a' - 1) := tri_mono'' hc_lt
      omega
    · have hb_lt : b ≤ a' - 1 := by have := hcan.1; omega
      have hc_lt : c ≤ a' - 1 := by have := hcan.2.1; omega
      have h2 : tri b ≤ tri (a' - 1) := tri_mono'' hb_lt
      have h3 : tri c ≤ tri (a' - 1) := tri_mono'' hc_lt
      omega
  have hc_le : c ≤ a' - 1 := by
    by_contra hgt; push Not at hgt
    have h1 : tri (a' + 1) ≤ tri a := tri_mono'' ha_ge
    have h2 : tri a' ≤ tri b := tri_mono'' (show a' ≤ b by have := hcan.2.1; omega)
    have h3 : tri a' ≤ tri c := tri_mono'' (by omega)
    have hs := tri_succ'' a'
    omega
  by_cases hS_ge : 3 * a' ≤ a + b + c
  · have h1 := tri_mono'' ha_ge
    have h2 := tri_mono'' hc_le
    have hs := tri_succ'' a'
    omega
  · -- Exact quadratic identity: (3*a' - S)*(3*a' + S - 3) = (a-b)^2 + (b-c)^2 + (a-c)^2 + 6
    have hta := two_mul_tri_int'' a
    have htb := two_mul_tri_int'' b
    have htc := two_mul_tri_int'' c
    have hta' := two_mul_tri_int'' a'
    have hQ3_z : (tri a : ℤ) + (tri b : ℤ) + (tri c : ℤ) + 1 = 3 * (tri a' : ℤ) := by
      exact_mod_cast hQ_3
    set az : ℤ := (a : ℤ); set bz : ℤ := (b : ℤ); set cz : ℤ := (c : ℤ); set kz : ℤ := (a' : ℤ)
    set Sz : ℤ := az + bz + cz
    set dz : ℤ := az - cz
    have hba_z : bz ≤ az := by dsimp only [az, bz]; exact_mod_cast hcan.1
    have hcb_z : cz ≤ bz := by dsimp only [bz, cz]; exact_mod_cast hcan.2.1
    have hprod_eq : (3 * kz - Sz) * (3 * kz + Sz - 3) =
        (az - bz) ^ 2 + (bz - cz) ^ 2 + dz ^ 2 + 6 := by
      dsimp only [az, bz, cz, kz, Sz, dz] at *
      linear_combination -6 * hQ3_z + 3 * hta + 3 * htb + 3 * htc - 9 * hta'
    have hvar_le : (az - bz) ^ 2 + (bz - cz) ^ 2 + dz ^ 2 ≤ 2 * dz ^ 2 := by
      have hterm : 0 ≤ (az - bz) * (bz - cz) := mul_nonneg (sub_nonneg.mpr hba_z) (sub_nonneg.mpr hcb_z)
      have hid : 2 * dz ^ 2 - ((az - bz) ^ 2 + (bz - cz) ^ 2 + dz ^ 2) = 2 * ((az - bz) * (bz - cz)) := by
        dsimp only [dz]; ring
      linarith
    have hprod_le : (3 * kz - Sz) * (3 * kz + Sz - 3) ≤ 2 * dz ^ 2 + 6 := by linarith
    have haz_ub : az ≤ 2 * kz - 1 := by
      by_contra hgt; push Not at hgt
      have htri_ub : (2 * kz) * (2 * kz - 1) ≤ az * (az - 1) := by
        have h1 : 2 * kz ≤ az := by omega
        have h2 : 2 * kz - 1 ≤ az - 1 := by omega
        exact mul_le_mul h1 h2 (by omega) (by omega)
      have htb_nn : (0 : ℤ) ≤ tri b := by positivity
      have htc_nn : (0 : ℤ) ≤ tri c := by positivity
      have hta_le : 2 * (tri a : ℤ) ≤ 6 * (tri a' : ℤ) - 2 := by linarith
      have hk10 : (10 : ℤ) ≤ kz := by omega
      have : 3 * kz * (kz - 1) - 2 < 2 * kz * (2 * kz - 1) := by
        have : 0 < kz ^ 2 + kz + 2 := by positivity
        linarith
      linarith
    have hsum_ge : 2 * (az + cz - 1) ≤ 3 * kz + Sz - 3 := by
      have hbz_nn : (0 : ℤ) ≤ bz := by positivity
      dsimp only [Sz]; linarith
    have hdiff_le : (3 * kz - Sz) * (2 * (az + cz - 1)) ≤ 2 * dz ^ 2 + 6 := by
      have h1 : 0 ≤ 3 * kz - Sz := by omega
      have h2 := mul_le_mul_of_nonneg_left hsum_ge h1
      linarith
    have hd_tri : 2 * ((tri a : ℤ) - (tri c : ℤ)) = dz * (az + cz - 1) := by
      dsimp only [dz]; linarith
    have hbig : 2 * (az + cz - 1) * ((t : ℤ) + 2) ≤ dz * (az + cz - 1) ^ 2 - 2 * dz ^ 2 - 6 := by
      set W : ℤ := az + cz - 1
      have hd_ge2 : 2 ≤ dz := by omega
      have hcz_ge0 : 0 ≤ cz := by positivity
      have hW_ge : 4 * (t : ℤ) + 10 ≤ W := by omega
      have htz_ge : 0 ≤ (t : ℤ) := by positivity
      have hW10 : 10 ≤ W := by omega
      have hd_ub : dz ≤ W + 1 := by dsimp only [dz, W]; omega
      have hfac : dz * W ^ 2 - 2 * dz ^ 2 - (2 * W ^ 2 - 8) = (dz - 2) * (W ^ 2 - 2 * dz - 4) := by ring
      have hinner : 0 ≤ W ^ 2 - 2 * dz - 4 := by
        have hWsq : 10 * W ≤ W ^ 2 := by
          have := mul_le_mul_of_nonneg_right hW10 (show 0 ≤ W by omega); linarith
        linarith
      have hge_2W2 : 2 * W ^ 2 - 8 ≤ dz * W ^ 2 - 2 * dz ^ 2 := by
        have := mul_nonneg (show 0 ≤ dz - 2 by omega) hinner; linarith
      have htail : 2 * W * ((t : ℤ) + 2) ≤ 2 * W ^ 2 - 14 := by
        have h1 : W - ((t : ℤ) + 2) ≥ 8 := by omega
        have h2 : 80 ≤ W * (W - ((t : ℤ) + 2)) := by
          have := mul_le_mul hW10 h1 (by omega) (by omega); linarith
        have h3 : 2 * W ^ 2 - 2 * W * ((t : ℤ) + 2) = 2 * (W * (W - ((t : ℤ) + 2))) := by ring
        linarith
      linarith
    have hgoal_z : 3 * kz + 2 + (t : ℤ) ≤ ((tri a : ℤ) - (tri c : ℤ)) + Sz := by
      have hW_pos : 0 < 2 * (az + cz - 1) := by omega
      have hmul_goal : 2 * (az + cz - 1) * (3 * kz - Sz + ((t : ℤ) + 2)) ≤
          2 * (az + cz - 1) * ((tri a : ℤ) - (tri c : ℤ)) := by
        have h1 : 2 * (az + cz - 1) * ((tri a : ℤ) - (tri c : ℤ)) = dz * (az + cz - 1) ^ 2 := by
          calc 2 * (az + cz - 1) * ((tri a : ℤ) - (tri c : ℤ))
              = (az + cz - 1) * (2 * ((tri a : ℤ) - (tri c : ℤ))) := by ring
            _ = (az + cz - 1) * (dz * (az + cz - 1)) := by rw [hd_tri]
            _ = dz * (az + cz - 1) ^ 2 := by ring
        linarith
      have hle := le_of_mul_le_mul_left hmul_goal hW_pos
      linarith
    have hz_nn : (0 : ℤ) ≤ zCount a b c := by positivity
    have hgoal_nat : 3 * a' + 2 + t ≤ (tri a - tri c) + (a + b + c) := by
      have : ((3 * a' + 2 + t : ℕ) : ℤ) ≤ (((tri a - tri c) + (a + b + c) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_sub hta_ge]; push_cast; linarith
      exact_mod_cast this
    omega

/-- **Generalized Cross-Level Overlap Theorem** for arbitrary slack `t : ℕ`:
for all `m ≥ 3 + t`, all `Q ≥ 3 * tri (4 * t + 9) + 1`, and ANY canonical triples summing to
`Q` and `Q + 1`, `Bmin m a' b' c' ≤ Bmax m a b c + (m - 2 - t)`. -/
theorem eureka_step_overlap_general (m t a b c a' b' c' : ℕ) (hm : 3 + t ≤ m)
    (hcan : Canonical a b c) (hcan' : Canonical a' b' c')
    (hQ_ge : 3 * tri (4 * t + 9) + 1 ≤ tri a + tri b + tri c)
    (hstep : tri a' + tri b' + tri c' = tri a + tri b + tri c + 1) :
    Bmin m a' b' c' ≤ Bmax m a b c + (m - 2 - t) := by
  set Q := tri a + tri b + tri c
  have hta_ge : tri c ≤ tri a := tri_mono'' (le_trans hcan.2.1 hcan.1)
  have hta'_ge : tri c' ≤ tri a' := tri_mono'' (le_trans hcan'.2.1 hcan'.1)
  have ha'_ge : 4 * t + 10 ≤ a' := by
    by_contra hlt; push Not at hlt
    have h1 := tri_mono'' (show a' ≤ 4 * t + 9 by omega)
    have h2 := tri_mono'' (show b' ≤ 4 * t + 9 by have := hcan'.1; omega)
    have h3 := tri_mono'' (show c' ≤ 4 * t + 9 by have := hcan'.2.1; omega)
    omega
  have hkey : a' + b' + c' + (2 + t) ≤
      (tri a' - tri c') + (tri a - tri c) + (a + b + c) + zCount a b c := by
    by_cases hflat : a' = c'
    · have hb'_eq : b' = a' := by have := hcan'.1; have := hcan'.2.1; omega
      have hQ_3 : tri a + tri b + tri c + 1 = 3 * tri a' := by
        have h := hstep; rw [hb'_eq, ← hflat] at h; omega
      have hfl := flat_case_slack_bound hcan ha'_ge hQ_3
      have hS' : a' + b' + c' = 3 * a' := by omega
      omega
    · have hlt' : c' < a' := by have := hcan'.1; have := hcan'.2.1; omega
      have hd'_ge : t + 2 ≤ tri a' - tri c' := by
        have h1 := tri_mono'' (show c' ≤ a' - 1 by omega)
        have hs := tri_succ'' (a' - 1)
        have hnat : a' - 1 + 1 = a' := by omega
        rw [hnat] at hs; omega
      have hQ9 : (9 : ℤ) ≤ Q := by
        have := tri_mono'' (show 9 ≤ 4 * t + 9 by omega)
        simp [show tri 9 = 36 by decide] at this; omega
      let f : ℤ := ((tri a : ℤ) - (tri c : ℤ)) + ((a : ℤ) + b + c) + (zCount a b c : ℤ)
      have hfsq : 24 * (Q : ℤ) + 9 ≤ (2 * f - 3) ^ 2 := f_sq_lower'' a b c hcan
      have hf_nn : (0 : ℤ) ≤ 2 * f - 3 := by
        have ha2 : 2 ≤ a := by
          have := hcan.2.2.1; by_contra hlt; push Not at hlt
          have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by have := hcan.1; omega
          have hc0 : c = 0 := by have := hcan.2.1; omega
          have : Q = 0 := by simp [Q, ha0, hb0, hc0, tri_zero]
          omega
        omega
      have hgsq : (2 * ((a' : ℤ) + b' + c') - 3) ^ 2 ≤ 24 * ((Q : ℤ) + 1) + 9 := by
        have h := g_sq_upper'' a' b' c'
        have hQ1 : (tri a' : ℤ) + (tri b' : ℤ) + (tri c' : ℤ) = (Q : ℤ) + 1 := by exact_mod_cast hstep
        simpa [hQ1] using h
      have hS'6 : (6 : ℤ) ≤ (a' : ℤ) + b' + c' := by omega
      have hS'_le_f : (a' : ℤ) + b' + c' ≤ f := caseB_bound'' hS'6 hfsq hgsq hf_nn
      omega
  unfold Bmin Bmax
  have hstep_m : (m - 1) * (tri a' + tri b' + tri c') = (m - 1) * (tri a + tri b + tri c) + (m - 1) := by
    rw [hstep, mul_add, mul_one]
  omega

/- Quintic Breakthrough (`t = 2`, `r ≤ m - 5`, `Ω(m⁵)`) -/

private def checkSmallOverlapSlack2 (a b c a' b' c' : Fin 5) : Bool :=
  let ta := tri a.val; let tb := tri b.val; let tc := tri c.val
  let ta' := tri a'.val; let tb' := tri b'.val; let tc' := tri c'.val
  let okCan := b.val ≤ a.val && c.val ≤ b.val && a.val != 1 && b.val != 1 && c.val != 1
  let okCan' := b'.val ≤ a'.val && c'.val ≤ b'.val && a'.val != 1 && b'.val != 1 && c'.val != 1
  let q := ta + tb + tc
  let q' := ta' + tb' + tc'
  if okCan && okCan' && 3 ≤ q && q ≤ 8 && q' == q + 1 then
    decide (a'.val + b'.val + c'.val + 4 ≤
      (ta' - tc') + (ta - tc) + (a.val + b.val + c.val) + zCount a.val b.val c.val)
  else true

private lemma small_overlap_slack2_all :
    ∀ a b c a' b' c' : Fin 5, checkSmallOverlapSlack2 a b c a' b' c' = true := by
  decide

private lemma caseA_slack2_aux1 {a a' : ℕ} (ha'4 : 4 ≤ a')
    (hta : (2 : ℤ) * (tri a : ℤ) = (a : ℤ) * ((a : ℤ) - 1))
    (hta' : (2 : ℤ) * (tri a' : ℤ) = (a' : ℤ) * ((a' : ℤ) - 1))
    (heq : (tri a : ℤ) = 3 * (tri a' : ℤ) - 1)
    (hale : a ≤ a' + 2) : False := by
  have hk : (4 : ℤ) ≤ a' := by omega
  have hal : (a : ℤ) ≤ (a' : ℤ) + 2 := by omega
  nlinarith

private lemma caseA_slack2_aux2 {a b a' : ℕ} (ha'4 : 4 ≤ a') (hb2 : 2 ≤ b) (hba : b ≤ a)
    (hta : (2 : ℤ) * (tri a : ℤ) = (a : ℤ) * ((a : ℤ) - 1))
    (htb : (2 : ℤ) * (tri b : ℤ) = (b : ℤ) * ((b : ℤ) - 1))
    (hta' : (2 : ℤ) * (tri a' : ℤ) = (a' : ℤ) * ((a' : ℤ) - 1))
    (heq : (tri a : ℤ) + (tri b : ℤ) = 3 * (tri a' : ℤ) - 1)
    (hsum : a + b ≤ a' + 3) : False := by
  have hk : (4 : ℤ) ≤ a' := by omega
  have hbz : (2 : ℤ) ≤ b := by omega
  have hbaz : (b : ℤ) ≤ a := by exact_mod_cast hba
  have hsz : (a : ℤ) + (b : ℤ) ≤ (a' : ℤ) + 3 := by exact_mod_cast hsum
  have hconv : (a : ℤ) * ((a : ℤ) - 1) + (b : ℤ) * ((b : ℤ) - 1) ≤
      ((a' : ℤ) + 1) * (a' : ℤ) + 2 := by
    have h1 : (a : ℤ) - 2 ≥ 0 := by linarith
    have h2 : (b : ℤ) - 2 ≥ 0 := by linarith
    have h3 : ((a : ℤ) + (b : ℤ)) * ((a : ℤ) + (b : ℤ) - 1) ≤ ((a' : ℤ) + 3) * ((a' : ℤ) + 2) := by
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hbaz) (sub_nonneg.mpr hbz)]
  nlinarith

private lemma eureka_step_overlap_slack2 (m a b c a' b' c' : ℕ) (hm : 5 ≤ m)
    (hcan : Canonical a b c) (hcan' : Canonical a' b' c')
    (hQ_ge : 3 ≤ tri a + tri b + tri c)
    (hstep : tri a' + tri b' + tri c' = tri a + tri b + tri c + 1) :
    Bmin m a' b' c' ≤ Bmax m a b c + (m - 4) := by
  set Q := tri a + tri b + tri c
  have hta_ge : tri c ≤ tri a := tri_mono'' (le_trans hcan.2.1 hcan.1)
  have hta'_ge : tri c' ≤ tri a' := tri_mono'' (le_trans hcan'.2.1 hcan'.1)
  have hkey : a' + b' + c' + 4 ≤
      (tri a' - tri c') + (tri a - tri c) + (a + b + c) + zCount a b c := by
    by_cases hQ_small : Q ≤ 8
    · have hle4 : ∀ x : ℕ, tri x ≤ 9 → x < 5 := by
        intro x hx; have := two_mul_tri x; by_contra hge; push Not at hge
        have : 20 ≤ x * (x - 1) := Nat.mul_le_mul hge (show 4 ≤ x - 1 by omega); omega
      have hchk := small_overlap_slack2_all
        ⟨a, hle4 a (by omega)⟩ ⟨b, hle4 b (by omega)⟩ ⟨c, hle4 c (by omega)⟩
        ⟨a', hle4 a' (by omega)⟩ ⟨b', hle4 b' (by omega)⟩ ⟨c', hle4 c' (by omega)⟩
      rcases hcan with ⟨hba, hcb, ha1, hb1, hc1⟩
      rcases hcan' with ⟨hba', hcb', ha'1, hb'1, hc'1⟩
      simpa [checkSmallOverlapSlack2, Q, hba, hcb, ha1, hb1, hc1, hba', hcb', ha'1, hb'1, hc'1,
        hQ_ge, hQ_small, hstep] using hchk
    · have hQ9 : (9 : ℤ) ≤ Q := by omega
      let f : ℤ := ((tri a : ℤ) - (tri c : ℤ)) + ((a : ℤ) + b + c) + (zCount a b c : ℤ)
      have hfsq : 24 * (Q : ℤ) + 9 ≤ (2 * f - 3) ^ 2 := f_sq_lower'' a b c hcan
      have hf_nn : (0 : ℤ) ≤ 2 * f - 3 := by
        have ha2 : 2 ≤ a := by
          have := hcan.2.2.1; by_contra hlt; push Not at hlt
          have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by have := hcan.1; omega
          have hc0 : c = 0 := by have := hcan.2.1; omega
          have : Q = 0 := by simp [Q, ha0, hb0, hc0, tri_zero]
          omega
        omega
      by_cases hflat : a' = c'
      · have hb'_eq : b' = a' := by have := hcan'.1; have := hcan'.2.1; omega
        have hQ_3 : tri a + tri b + tri c + 1 = 3 * tri a' := by
          have h := hstep; rw [hb'_eq, ← hflat] at h; omega
        have ha'_ge4 : 4 ≤ a' := by
          by_contra hlt; push Not at hlt
          have := tri_mono'' (show a' ≤ 3 by omega)
          simp only [tri_three] at this; omega
        have hstep_pred : tri a' = tri (a' - 1) + (a' - 1) := by
          have h := tri_succ'' (a' - 1)
          have hnat : a' - 1 + 1 = a' := by omega
          rwa [hnat] at h
        have ha_ge : a' + 1 ≤ a := by
          by_contra hlt; push Not at hlt
          have h1 : tri a ≤ tri a' := tri_mono'' (by omega)
          by_cases hba_eq : b = a'
          · have hb_eq : tri b = tri a' := by rw [hba_eq]
            have hc_lt : c ≤ a' - 1 := by
              by_contra hcge; push Not at hcge
              have h3 : tri a' ≤ tri c := tri_mono'' (by omega)
              omega
            have h3 : tri c ≤ tri (a' - 1) := tri_mono'' hc_lt
            omega
          · have hb_lt : b ≤ a' - 1 := by have := hcan.1; omega
            have hc_lt : c ≤ a' - 1 := by have := hcan.2.1; omega
            have h2 : tri b ≤ tri (a' - 1) := tri_mono'' hb_lt
            have h3 : tri c ≤ tri (a' - 1) := tri_mono'' hc_lt
            omega
        have hc_le : c ≤ a' - 1 := by
          by_contra hgt; push Not at hgt
          have h1 : tri (a' + 1) ≤ tri a := tri_mono'' ha_ge
          have h2 : tri a' ≤ tri b := tri_mono'' (show a' ≤ b by have := hcan.2.1; omega)
          have h3 : tri a' ≤ tri c := tri_mono'' (by omega)
          have hs := tri_succ'' a'
          omega
        have hd_ge : 2 * a' - 1 ≤ tri a - tri c := by
          have h1 : tri (a' + 1) ≤ tri a := tri_mono'' ha_ge
          have h2 : tri c ≤ tri (a' - 1) := tri_mono'' hc_le
          have hs := tri_succ'' a'
          omega
        have hS'_eq : a' + b' + c' = 3 * a' := by omega
        by_cases hbig : a' + 5 ≤ a + b + c + zCount a b c
        · omega
        · by_cases hc0 : c = 0
          · by_cases hb0 : b = 0
            · have hz : zCount a b c = 2 := by
                have ha0 : a ≠ 0 := by omega
                simp [zCount, ha0, hb0, hc0]
              have heq : (tri a : ℤ) = 3 * (tri a' : ℤ) - 1 := by
                have hnat : tri a = 3 * tri a' - 1 := by
                  have hq := hQ_3; rw [hb0, hc0, tri_zero] at hq; omega
                omega
              exact (caseA_slack2_aux1 ha'_ge4 (two_mul_tri_int'' a) (two_mul_tri_int'' a') heq (by omega)).elim
            · have hb2 : 2 ≤ b := by have := hcan.2.2.2.1; omega
              have hz : zCount a b c = 1 := by
                have ha0 : a ≠ 0 := by omega
                simp [zCount, ha0, hb0, hc0]
              have heq : (tri a : ℤ) + (tri b : ℤ) = 3 * (tri a' : ℤ) - 1 := by
                have hnat : tri a + tri b = 3 * tri a' - 1 := by
                  have hq := hQ_3; rw [hc0, tri_zero] at hq; omega
                omega
              exact (caseA_slack2_aux2 ha'_ge4 hb2 hcan.1 (two_mul_tri_int'' a) (two_mul_tri_int'' b)
                (two_mul_tri_int'' a') heq (by omega)).elim
          · have hc2 : 2 ≤ c := by have := hcan.2.2.2.2; omega
            have hb2 : 2 ≤ b := by have := hcan.2.1; omega
            omega
      · have hlt' : c' < a' := by have := hcan'.1; have := hcan'.2.1; omega
        have ha'_ge4 : 4 ≤ a' := by
          by_contra hlt; push Not at hlt
          have h1 := tri_mono'' (show a' ≤ 3 by omega)
          have h2 := tri_mono'' (show b' ≤ 3 by have := hcan'.1; omega)
          have h3 := tri_mono'' (show c' ≤ 3 by omega)
          simp only [tri_three] at h1 h2 h3; omega
        have hgsq : (2 * ((a' : ℤ) + b' + c') - 3) ^ 2 ≤ 24 * ((Q : ℤ) + 1) + 9 := by
          have h := g_sq_upper'' a' b' c'
          have hQ1 : (tri a' : ℤ) + (tri b' : ℤ) + (tri c' : ℤ) = (Q : ℤ) + 1 := by exact_mod_cast hstep
          simpa [hQ1] using h
        by_cases hS6 : (6 : ℤ) ≤ (a' : ℤ) + b' + c'
        · have hf_ge_S' : (a' : ℤ) + b' + c' ≤ f := caseB_bound'' hS6 hfsq hgsq hf_nn
          by_cases hd'4 : 4 ≤ tri a' - tri c'
          · omega
          · -- Since a' ≥ 4 and c' < a', tri a' - tri c' ≤ 3 implies a' = 4, c' = 3!
            have ha'4 : a' = 4 := by
              by_contra hne
              have ha'5 : 5 ≤ a' := by omega
              have h1 := tri_mono'' (show c' ≤ a' - 1 by omega)
              have hs := tri_succ'' (a' - 1)
              have hnat : a' - 1 + 1 = a' := by omega
              rw [hnat] at hs; omega
            have hc'3 : c' = 3 := by
              by_contra hne
              have hc'2 : c' ≤ 2 := by omega
              have := tri_mono'' hc'2
              simp [ha'4, show tri 4 = 6 by decide, tri_two] at *; omega
            have hb'34 : b' = 3 ∨ b' = 4 := by have := hcan'.1; have := hcan'.2.1; omega
            rcases hb'34 with hb'3 | hb'4
            · -- (4, 3, 3) => Q = 11: unique canonical triple is (5, 2, 0), giving f = 18 ≥ 11
              have hQ11 : tri a + tri b + tri c = 11 := by
                have := hstep; subst ha'4 hb'3 hc'3
                simp [show tri 4 = 6 by decide, tri_three] at this; omega
              have ha_le5 : a ≤ 5 := by
                by_contra hge; push Not at hge
                have := tri_mono'' hge
                simp [show tri 6 = 15 by decide] at this; omega
              have ha5 : a = 5 := by
                by_contra hne
                have ha_le4 : a ≤ 4 := by omega
                rcases hcan with ⟨hba, hcb, ha1, hb1, hc1⟩
                interval_cases a <;> simp_all [show tri 4 = 6 by decide, tri_three, tri_two, tri_zero]
                all_goals interval_cases b <;> simp_all [show tri 4 = 6 by decide, tri_three, tri_two, tri_zero]
                all_goals interval_cases c <;> simp_all [show tri 4 = 6 by decide, tri_three, tri_two, tri_zero]
              have hbc : b = 2 ∧ c = 0 := by
                subst ha5; rcases hcan with ⟨hba, hcb, _, hb1, hc1⟩
                have h1 : tri b + tri c = 1 := by simp [show tri 5 = 10 by decide] at hQ11; omega
                have hble2 : b ≤ 2 := by
                  by_contra hge; push Not at hge
                  have := tri_mono'' hge; simp [tri_three] at this; omega
                interval_cases b <;> interval_cases c <;> simp_all [tri_two, tri_zero]
              subst ha5
              rcases hbc with ⟨rfl, rfl⟩
              subst ha'4 hb'3 hc'3
              norm_num [show tri 5 = 10 by decide, show tri 4 = 6 by decide, tri_three, tri_two, tri_zero, zCount]
            · -- (4, 4, 3) => Q = 14: unique canonical triple is (5, 3, 2), giving f = 19 ≥ 12
              have hQ14 : tri a + tri b + tri c = 14 := by
                have := hstep; subst ha'4 hb'4 hc'3
                simp [show tri 4 = 6 by decide, tri_three] at this; omega
              have ha_le5 : a ≤ 5 := by
                by_contra hge; push Not at hge
                have := tri_mono'' hge
                simp [show tri 6 = 15 by decide] at this; omega
              have ha5 : a = 5 := by
                by_contra hne
                have ha_le4 : a ≤ 4 := by omega
                rcases hcan with ⟨hba, hcb, ha1, hb1, hc1⟩
                interval_cases a <;> simp_all [show tri 4 = 6 by decide, tri_three, tri_two, tri_zero]
                all_goals interval_cases b <;> simp_all [show tri 4 = 6 by decide, tri_three, tri_two, tri_zero]
                all_goals interval_cases c <;> simp_all [show tri 4 = 6 by decide, tri_three, tri_two, tri_zero]
              have hbc : b = 3 ∧ c = 2 := by
                subst ha5; rcases hcan with ⟨hba, hcb, _, hb1, hc1⟩
                have h4 : tri b + tri c = 4 := by simp [show tri 5 = 10 by decide] at hQ14; omega
                have hble3 : b ≤ 3 := by
                  by_contra hge; push Not at hge
                  have := tri_mono'' hge; simp [show tri 4 = 6 by decide] at this; omega
                interval_cases b <;> interval_cases c <;> simp_all [tri_three, tri_two, tri_zero]
              subst ha5
              rcases hbc with ⟨rfl, rfl⟩
              subst ha'4 hb'4 hc'3
              norm_num [show tri 5 = 10 by decide, show tri 4 = 6 by decide, tri_three, tri_two, zCount]
        · -- S' ≤ 5, a' ≥ 4, b', c' ≠ 1 => (5, 0, 0), Q = 9
          have hb'0 : b' = 0 := by have := hcan'.2.2.2.1; omega
          have hc'0 : c' = 0 := by have := hcan'.2.1; omega
          have ha'5 : a' = 5 := by
            have hta'Q : tri a' = Q + 1 := by rw [hb'0, hc'0, tri_zero] at hstep; omega
            by_contra hne
            have hle4 : a' ≤ 4 := by omega
            have := tri_mono'' hle4
            simp [show tri 4 = 6 by decide] at this; omega
          subst ha'5 hb'0 hc'0
          simp [show tri 5 = 10 by decide, tri_zero] at hstep ⊢
          omega
  unfold Bmin Bmax
  have hstep_m : (m - 1) * (tri a' + tri b' + tri c') = (m - 1) * (tri a + tri b + tri c) + (m - 1) := by
    rw [hstep, mul_add, mul_one]
  omega

/-- **Slack-2 Interval Theorem (`r ≤ m - 5`)**: for all `m ≥ 8` and all
`n ∈ [3m, (m - 1) * (m - 4)]`, `Conjecture4SlackAt m 2 n` holds. -/
theorem conjecture4_slack2_interval (m n : ℕ) (hm : 8 ≤ m)
    (hlo : 3 * m ≤ n) (hhi : n ≤ (m - 1) * (m - 4)) :
    Conjecture4SlackAt m 2 n := by
  have hcov_all : ∀ k : ℕ, 3 + k ≤ m - 4 →
      ∃ a b c : ℕ, Canonical a b c ∧ tri a + tri b + tri c = 3 + k ∧
        ∀ n', 3 * m ≤ n' → n' ≤ Bmax m a b c + (m - 5) → Conjecture4SlackAt m 2 n' := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨3, 0, 0, ⟨by omega, by omega, by omega, by omega, by omega⟩, by simp [tri_three, tri_zero], ?_⟩
      intro n' hlo' hhi'
      have hBmin : Bmin m 3 0 0 = 3 * m := by simp [Bmin, tri_three, tri_zero]; omega
      exact canonical_covers_slack_of_spread_le m 2 3 0 0 (by omega)
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp [tri_three, tri_zero]; omega)
        n' (by omega) hhi'
    | succ k ih =>
      intro hk
      obtain ⟨a, b, c, hcan, hQ, hcov⟩ := ih (by omega)
      obtain ⟨a', b', c', hcan', hQ'⟩ := gauss_eureka_canonical (3 + (k + 1))
      have hQ'' : tri a' + tri b' + tri c' = 3 + (k + 1) := hQ'.symm
      refine ⟨a', b', c', hcan', hQ'', ?_⟩
      intro n' hlo' hhi'
      have hov := eureka_step_overlap_slack2 m a b c a' b' c' (by omega) hcan hcan' (by omega) (by omega)
      by_cases hprev : n' ≤ Bmax m a b c + (m - 5)
      · exact hcov n' hlo' hprev
      · have hspread : tri a' - tri c' ≤ m - 4 := by omega
        exact canonical_covers_slack_of_spread_le m 2 a' b' c' (by omega) hcan' hspread
          n' (by omega) hhi'
  obtain ⟨a, b, c, _, hQ, hcov⟩ := hcov_all (m - 7) (by omega)
  have hQ_eq : tri a + tri b + tri c = m - 4 := by omega
  apply hcov n hlo
  have hBmax_ge : (m - 1) * (m - 4) ≤ Bmax m a b c + (m - 5) := by
    unfold Bmax; rw [hQ_eq]; omega
  exact le_trans hhi hBmax_ge

/-- **Unconditional Quintic Breakthrough (`Ω(m⁵)`) for `OeisA160324.conjecture2`**:
For all `m ≥ 40` and all `n ≤ m ^ 5 / 32`, `Conjecture2At m n` holds unconditionally. -/
theorem conjecture2_quintic (m n : ℕ) (hm : 40 ≤ m) (hn : n ≤ m ^ 5 / 32) :
    Conjecture2At m n := by
  by_cases hcub : n ≤ m ^ 3 / 4
  · exact conjecture2_cubic m n (by omega) hcub
  · let L : ℕ := 3 * m
    let U0 : ℕ := (m - 1) * (m - 4)
    have hL_le_cub : L ≤ m ^ 3 / 4 := by
      have hm2 : 40 * m ≤ m * m := Nat.mul_le_mul_right m hm
      have hm3 : m * (40 * m) ≤ m * (m * m) := Nat.mul_le_mul_left m hm2
      have hpow : m ^ 3 = m * (m * m) := by ring
      have hle : 4 * L ≤ m ^ 3 := by
        dsimp only [L]
        calc 4 * (3 * m) = 12 * m := by ring
          _ ≤ 40 * m := Nat.mul_le_mul_right m (by omega)
          _ ≤ m * (40 * m) := Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ m * (m * m) := hm3
          _ = m ^ 3 := hpow.symm
      omega
    have hcov0 : ∀ n', L ≤ n' → n' ≤ U0 → Conjecture2WindowFree m 3 5 n' := fun n' h1 h2 =>
      conjecture2WindowFree_of_slack m 2 n' (by omega) (conjecture4_slack2_interval m n' (by omega) h1 h2)
    have hLU0 : L ≤ U0 := by
      have h1 : 36 ≤ m - 4 := by omega
      have h2 : 39 ≤ m - 1 := by omega
      have h3 : 4 * m ≤ (m - 1) * 36 := by omega
      have h4 : (m - 1) * 36 ≤ (m - 1) * (m - 4) := Nat.mul_le_mul_left _ h1
      omega
    let X1 : ℕ := m - 10
    have hstep1 : (m + 3 - 1) * (X1 - 1) + 1 ≤ U0 - L := by
      have h1 : m + 3 - 1 = m + 2 := by omega
      have h2 : X1 - 1 = m - 11 := by omega
      rw [h1, h2]
      have hlhs : (((m + 2) * (m - 11) + 1 : ℕ) : ℤ) = ((m + 2 : ℤ) * ((m : ℤ) - 11) + 1) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 11 ≤ m)]; push_cast; ring
      have : (((m + 2) * (m - 11) + 1 : ℕ) : ℤ) ≤ ((U0 - L : ℕ) : ℤ) := by
        rw [Nat.cast_sub hLU0]; dsimp only [U0, L]
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]
        rw [hlhs]; push_cast; nlinarith [show (40 : ℤ) ≤ m by omega]
      exact_mod_cast this
    let U1 : ℕ := polygonalNumber (m + 4) X1 + U0
    have hcov1 : ∀ n', L ≤ n' → n' ≤ U1 → Conjecture2WindowFree m 4 5 n' :=
      conjecture2_buffer_extend m 3 5 L U0 X1 (by omega) (by omega) (by omega) hLU0 hstep1 hcov0
    let X2 : ℕ := (m - 20) * m / 2
    have hU1_lb : 2 * ((U1 : ℤ) - (L : ℤ)) =
        (m : ℤ) ^ 3 - 17 * (m : ℤ) ^ 2 + 54 * (m : ℤ) + 208 := by
      have h2t : 2 * tri X1 = X1 * (X1 - 1) := two_mul_tri X1
      have hp : 2 * polygonalNumber (m + 4) X1 = (m + 2) * (X1 * (X1 - 1)) + 2 * X1 := by
        rw [polygonalNumber_eq_tri, show m + 4 - 2 = m + 2 by omega]
        calc 2 * ((m + 2) * tri X1 + X1)
            = (m + 2) * (2 * tri X1) + 2 * X1 := by ring
          _ = (m + 2) * (X1 * (X1 - 1)) + 2 * X1 := by rw [h2t]
      have hpz : 2 * (polygonalNumber (m + 4) X1 : ℤ) =
          ((m : ℤ) + 2) * (((m : ℤ) - 10) * ((m : ℤ) - 11)) + 2 * ((m : ℤ) - 10) := by
        have hc : ((2 * polygonalNumber (m + 4) X1 : ℕ) : ℤ) =
            (((m + 2) * (X1 * (X1 - 1)) + 2 * X1 : ℕ) : ℤ) := by exact_mod_cast hp
        have hX1_sub : X1 - 1 = m - 11 := by omega
        rw [hX1_sub] at hc
        dsimp only [X1] at hc
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 10 ≤ m),
          Nat.cast_sub (by omega : 11 ≤ m)] at hc
        push_cast at hc
        linarith
      have hU0z : (U0 : ℤ) = ((m : ℤ) - 1) * ((m : ℤ) - 4) := by
        dsimp only [U0]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]; push_cast; ring
      have hU1z : (U1 : ℤ) = (polygonalNumber (m + 4) X1 : ℤ) + (U0 : ℤ) := by dsimp only [U1]; push_cast; rfl
      have hLz : (L : ℤ) = 3 * (m : ℤ) := by dsimp only [L]; push_cast; ring
      linarith
    have hLU1 : L ≤ U1 := by
      have hm_z : (40 : ℤ) ≤ m := by omega
      have hpos : 0 ≤ (m : ℤ) ^ 2 * ((m : ℤ) - 17) + 54 * (m : ℤ) + 208 := by
        nlinarith [mul_nonneg (show 0 ≤ (m : ℤ) ^ 2 by positivity) (show 0 ≤ (m : ℤ) - 17 by omega)]
      have : (L : ℤ) ≤ (U1 : ℤ) := by linarith
      exact_mod_cast this
    have hX2_pos : 1 ≤ X2 := by
      dsimp only [X2]
      have hprod : 2 ≤ (m - 20) * m := by
        have h1 : 20 ≤ m - 20 := by omega
        exact le_trans (by norm_num : 2 ≤ 20 * 40) (Nat.mul_le_mul h1 hm)
      exact Nat.div_pos hprod (by omega)
    have hstep2 : (m + 4 - 1) * (X2 - 1) + 1 ≤ U1 - L := by
      have hX2_le : 2 * X2 ≤ (m - 20) * m := Nat.mul_div_le _ 2
      have hz : 2 * (((m + 4 - 1) * (X2 - 1) + 1 : ℕ) : ℤ) ≤ 2 * ((U1 - L : ℕ) : ℤ) := by
        have hsub : ((U1 - L : ℕ) : ℤ) = (U1 : ℤ) - (L : ℤ) := Nat.cast_sub hLU1
        have hX2z : 2 * (X2 : ℤ) ≤ ((m : ℤ) - 20) * (m : ℤ) := by
          have : ((2 * X2 : ℕ) : ℤ) ≤ (((m - 20) * m : ℕ) : ℤ) := by exact_mod_cast hX2_le
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 20 ≤ m)] at this
          push_cast at this; linarith
        have hm3 : ((m + 4 - 1 : ℕ) : ℤ) = (m : ℤ) + 3 := by omega
        rw [Nat.cast_add, Nat.cast_mul, hm3, Nat.cast_sub hX2_pos, hsub]
        push_cast
        have hmul : ((m : ℤ) + 3) * (2 * (X2 : ℤ) - 2) + 2 ≤
            ((m : ℤ) + 3) * (((m : ℤ) - 20) * (m : ℤ) - 2) + 2 := by
          have := mul_le_mul_of_nonneg_left (show 2 * (X2 : ℤ) - 2 ≤ ((m : ℤ) - 20) * (m : ℤ) - 2 by linarith)
            (show (0 : ℤ) ≤ (m : ℤ) + 3 by omega)
          linarith
        have hdiff : ((m : ℤ) ^ 3 - 17 * (m : ℤ) ^ 2 + 54 * (m : ℤ) + 208) -
            (((m : ℤ) + 3) * (((m : ℤ) - 20) * (m : ℤ) - 2) + 2) = 116 * (m : ℤ) + 212 := by ring
        linarith [show (40 : ℤ) ≤ m by omega]
      exact_mod_cast (by linarith : (((m + 4 - 1) * (X2 - 1) + 1 : ℕ) : ℤ) ≤ ((U1 - L : ℕ) : ℤ))
    let U2 : ℕ := polygonalNumber (m + 5) X2 + U1
    have hU2_ge : m ^ 5 / 32 ≤ U2 := by
      have hX2_lb : ((m : ℤ) - 20) * (m : ℤ) - 1 ≤ 2 * (X2 : ℤ) := by
        have hmod := Nat.div_add_mod ((m - 20) * m) 2
        have hlt : ((m - 20) * m) % 2 ≤ 1 := by omega
        have hc : ((2 * X2 + ((m - 20) * m) % 2 : ℕ) : ℤ) = (((m - 20) * m : ℕ) : ℤ) := by
          exact_mod_cast hmod
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 20 ≤ m)] at hc
        push_cast at hc
        omega
      have hp2 : 2 * polygonalNumber (m + 5) X2 = (m + 3) * (X2 * (X2 - 1)) + 2 * X2 := by
        have h2t : 2 * tri X2 = X2 * (X2 - 1) := two_mul_tri X2
        rw [polygonalNumber_eq_tri, show m + 5 - 2 = m + 3 by omega]
        calc 2 * ((m + 3) * tri X2 + X2)
            = (m + 3) * (2 * tri X2) + 2 * X2 := by ring
          _ = (m + 3) * (X2 * (X2 - 1)) + 2 * X2 := by rw [h2t]
      have hp2z : 8 * (polygonalNumber (m + 5) X2 : ℤ) =
          ((m : ℤ) + 3) * (2 * (X2 : ℤ)) * (2 * (X2 : ℤ) - 2) + 8 * (X2 : ℤ) := by
        have hc : ((2 * polygonalNumber (m + 5) X2 : ℕ) : ℤ) =
            (((m + 3) * (X2 * (X2 - 1)) + 2 * X2 : ℕ) : ℤ) := by exact_mod_cast hp2
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hX2_pos] at hc
        push_cast at hc
        linarith
      have hU2_lb_z : (m : ℤ) ^ 5 ≤ 32 * (U2 : ℤ) := by
        have hm_z : (40 : ℤ) ≤ m := by omega
        have hhalf : (m : ℤ) ^ 2 - 6 ≤ 2 * (2 * (X2 : ℤ) - 2) := by
          have : (m : ℤ) ^ 2 ≤ 2 * (((m : ℤ) - 20) * (m : ℤ)) := by
            nlinarith [mul_nonneg (show 0 ≤ (m : ℤ) by omega) (show 0 ≤ (m : ℤ) - 40 by omega)]
          linarith
        have hhalf2 : (m : ℤ) ^ 2 - 6 ≤ 2 * (2 * (X2 : ℤ)) := by linarith
        have hsq_nn : 0 ≤ (m : ℤ) ^ 2 - 6 := by nlinarith
        have hprod_lb : ((m : ℤ) ^ 2 - 6) ^ 2 ≤ 4 * ((2 * (X2 : ℤ)) * (2 * (X2 : ℤ) - 2)) := by
          have h1 := mul_le_mul hhalf2 hhalf hsq_nn (by linarith)
          linarith
        have hmp : ((m : ℤ) + 3) * ((m : ℤ) ^ 2 - 6) ^ 2 ≤
            4 * (((m : ℤ) + 3) * ((2 * (X2 : ℤ)) * (2 * (X2 : ℤ) - 2))) := by
          have h1 := mul_le_mul_of_nonneg_left hprod_lb (show 0 ≤ (m : ℤ) + 3 by omega)
          linarith
        have hdiff_id : ((m : ℤ) + 3) * ((m : ℤ) ^ 2 - 6) ^ 2 - (m : ℤ) ^ 5 =
            (m : ℤ) ^ 2 * (3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) - 36) + (36 * (m : ℤ) + 108) := by ring
        have hpos_d : 0 ≤ 3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) - 36 := by
          have h1 : 12 * (m : ℤ) + 36 ≤ 40 * (m : ℤ) := by omega
          have h2 : 40 * (m : ℤ) ≤ (m : ℤ) ^ 2 := by
            have := mul_le_mul_of_nonneg_right hm_z (show 0 ≤ (m : ℤ) by omega); linarith
          linarith
        have hpoly5 : (m : ℤ) ^ 5 ≤ 32 * (polygonalNumber (m + 5) X2 : ℤ) := by
          have hX2_nn : (0 : ℤ) ≤ X2 := by positivity
          have hA : ((m : ℤ) + 3) * ((m : ℤ) ^ 2 - 6) ^ 2 ≤ 32 * (polygonalNumber (m + 5) X2 : ℤ) := by
            linarith
          have hB : 0 ≤ (m : ℤ) ^ 2 * (3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) - 36) :=
            mul_nonneg (sq_nonneg _) hpos_d
          linarith
        have hU2z : (polygonalNumber (m + 5) X2 : ℤ) ≤ (U2 : ℤ) := by
          dsimp only [U2]; rw [Nat.cast_add]; linarith [Int.natCast_nonneg U1]
        linarith
      have hU2_nat : m ^ 5 ≤ 32 * U2 := by exact_mod_cast hU2_lb_z
      omega
    have hcov2 := conjecture2_buffer_extend m 4 5 L U1 X2 (by omega) (by omega) (by omega) hLU1 hstep2 hcov1
    exact conjecture2At_of_windowFree (hcov2 n (by omega) (le_trans hn hU2_ge))

/- Super-Polynomial Degree-Doubling Tower (`Ω(m^(2^t + 1))`) -/

private lemma conjecture4_slack_general_interval (t m : ℕ)
    (hm : max 128 (16 * (4 * t + 10) ^ 2) ≤ m) :
    ∃ L_t : ℕ, L_t ≤ m ^ 2 / 4 ∧
      ∀ n', L_t ≤ n' → n' ≤ (m - 1) * (m - 2 - t) → Conjecture4SlackAt m t n' := by
  have hm128 : 128 ≤ m := le_trans (le_max_left _ _) hm
  have hm_t : 16 * (4 * t + 10) ^ 2 ≤ m := le_trans (le_max_right _ _) hm
  have hsq_lin : 160 * (4 * t + 10) ≤ m := by
    have : 10 ≤ 4 * t + 10 := by omega
    nlinarith
  have ht_le_m : 4 + t ≤ m := by nlinarith
  let Q0 : ℕ := 3 * tri (4 * t + 9) + 1
  have hQ0_ub : 2 * Q0 ≤ 3 * (4 * t + 10) ^ 2 := by
    have h2t : 2 * tri (4 * t + 9) = (4 * t + 9) * (4 * t + 8) := by
      have h := two_mul_tri (4 * t + 9)
      have : 4 * t + 9 - 1 = 4 * t + 8 := by omega
      rwa [this] at h
    have hz : 2 * (Q0 : ℤ) ≤ 3 * (4 * (t : ℤ) + 10) ^ 2 := by
      have hc : (2 * (tri (4 * t + 9) : ℤ)) = (4 * (t : ℤ) + 9) * (4 * (t : ℤ) + 8) := by
        exact_mod_cast h2t
      dsimp only [Q0]; push_cast; linarith
    exact_mod_cast hz
  have hQ0_le_hi : Q0 ≤ m - 2 - t := by
    have h2 : 2 * Q0 ≤ 2 * (m - 2 - t) := by
      have : 3 * (4 * t + 10) ^ 2 ≤ 2 * (m - 2 - t) := by omega
      omega
    omega
  have hmt : 4 + t ≤ m := ht_le_m
  obtain ⟨a0, b0, c0, hcan0, hQ0_eq⟩ := gauss_eureka_canonical Q0
  let L_t : ℕ := Bmin m a0 b0 c0
  have hLt_le : L_t ≤ m ^ 2 / 4 := by
    have hS0 : a0 + b0 + c0 ≤ 3 * Q0 := by
      have hle_tri : ∀ x : ℕ, x ≠ 1 → x ≤ 2 * tri x := by
        intro x hx; have := two_mul_tri x
        cases x with
        | zero => simp
        | succ k =>
          cases k with
          | zero => contradiction
          | succ j =>
            have h2 : 2 * tri (j + 1 + 1) = (j + 1 + 1) * (j + 1) := by
              have := two_mul_tri (j + 1 + 1)
              have hsub : j + 1 + 1 - 1 = j + 1 := by omega
              rwa [hsub] at this
            have h3 : j + 1 + 1 ≤ (j + 1 + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
            omega
      have h1 := hle_tri a0 hcan0.2.2.1
      have h2 := hle_tri b0 hcan0.2.2.2.1
      have h3 := hle_tri c0 hcan0.2.2.2.2
      omega
    have hbm : L_t ≤ (m + 4) * Q0 := by
      have hsum : tri a0 + tri b0 + tri c0 = Q0 := hQ0_eq.symm
      have hsub : tri b0 + 2 * tri c0 ≤ 2 * Q0 := by
        have := tri_mono'' hcan0.2.1; omega
      have hdist : (m + 4) * Q0 = (m - 1) * Q0 + 5 * Q0 := by
        have : m + 4 = (m - 1) + 5 := by omega
        rw [this, add_mul]
      have hB : L_t = (m - 1) * Q0 + (tri b0 + 2 * tri c0) + (a0 + b0 + c0) := by
        unfold L_t Bmin; rw [hsum]
      rw [hB, hdist]
      omega
    have hm_bound : 4 * ((m + 4) * Q0) ≤ m ^ 2 := by
      have h1 : 4 * (m + 4) ≤ 5 * m := by omega
      have h2 : 2 * (5 * Q0) ≤ 15 * (4 * t + 10) ^ 2 := by omega
      have h3 : 16 * (4 * t + 10) ^ 2 ≤ m := hm_t
      have h4 : 5 * Q0 ≤ m := by omega
      have h5 : (5 * m) * Q0 ≤ m * m := by
        have : 5 * Q0 * m ≤ m * m := Nat.mul_le_mul_right m h4
        linarith
      have h6 : 4 * ((m + 4) * Q0) ≤ (5 * m) * Q0 := by
        have := Nat.mul_le_mul_right Q0 h1
        linarith
      have hsq : m ^ 2 = m * m := by ring
      omega
    omega
  have hcov_all : ∀ k : ℕ, Q0 + k ≤ m - 2 - t →
      ∃ a b c : ℕ, Canonical a b c ∧ tri a + tri b + tri c = Q0 + k ∧
        ∀ n', L_t ≤ n' → n' ≤ Bmax m a b c + (m - 3 - t) → Conjecture4SlackAt m t n' := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨a0, b0, c0, hcan0, by omega, ?_⟩
      intro n' hlo' hhi'
      have hsp : tri a0 - tri c0 ≤ m - 2 - t := by omega
      exact canonical_covers_slack_of_spread_le m t a0 b0 c0 hmt hcan0 hsp n' hlo' hhi'
    | succ k ih =>
      intro hk
      obtain ⟨a, b, c, hcan, hQ, hcov⟩ := ih (by omega)
      obtain ⟨a', b', c', hcan', hQ'⟩ := gauss_eureka_canonical (Q0 + (k + 1))
      have hQ'' : tri a' + tri b' + tri c' = Q0 + (k + 1) := hQ'.symm
      refine ⟨a', b', c', hcan', hQ'', ?_⟩
      intro n' hlo' hhi'
      have hov : Bmin m a' b' c' ≤ Bmax m a b c + (m - 2 - t) :=
        eureka_step_overlap_general m t a b c a' b' c' (by omega) hcan hcan' (by omega) (by omega)
      by_cases hprev : n' ≤ Bmax m a b c + (m - 3 - t)
      · exact hcov n' hlo' hprev
      · have hlo_new : Bmin m a' b' c' ≤ n' := by omega
        have hsp : tri a' - tri c' ≤ m - 2 - t := by omega
        exact canonical_covers_slack_of_spread_le m t a' b' c' hmt hcan' hsp n' hlo_new hhi'
  obtain ⟨a, b, c, _, hQ, hcov⟩ := hcov_all (m - 2 - t - Q0) (by omega)
  refine ⟨L_t, hLt_le, fun n' hlo' hhi' => hcov n' hlo' ?_⟩
  have hQ_eq : tri a + tri b + tri c = m - 2 - t := by omega
  have hBmax_ge : (m - 1) * (m - 2 - t) ≤ Bmax m a b c + (m - 3 - t) := by
    unfold Bmax; rw [hQ_eq]; omega
  exact le_trans hhi' hBmax_ge

/-- **Unconditional Super-Polynomial Degree-Doubling Tower (`Ω(m^(2^t + 1))`) for `conjecture2`**:
For every `t : ℕ`, every `m ≥ max 128 (16 * (4 * t + 10) ^ 2)`, and every
`n ≤ 32 * m * (m / 64) ^ (2 ^ t)`, `OeisA160324.conjecture2` holds unconditionally. -/
theorem conjecture2_degree_tower (t m n : ℕ)
    (hm : max 128 (16 * (4 * t + 10) ^ 2) ≤ m)
    (hn : n ≤ 32 * m * (m / 64) ^ (2 ^ t)) :
    Conjecture2At m n := by
  have hm128 : 128 ≤ m := le_trans (le_max_left _ _) hm
  have hm_t : 16 * (4 * t + 10) ^ 2 ≤ m := le_trans (le_max_right _ _) hm
  have ht_lin : 160 * (4 * t + 10) ≤ m := by
    have : 10 ≤ 4 * t + 10 := by omega
    nlinarith
  obtain ⟨L_t, hLt_le, hbase_cov⟩ := conjecture4_slack_general_interval t m hm
  by_cases hlow : n ≤ L_t
  · have h2le3 : m ^ 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact conjecture2_cubic m n (by omega) (le_trans hlow (le_trans hLt_le (Nat.div_le_div_right h2le3)))
  · have htower : ∀ j ≤ t,
        ∃ U : ℕ,
          L_t + 32 * m * (m / 64) ^ (2 ^ j) ≤ U ∧
          ∀ n', L_t ≤ n' → n' ≤ U → Conjecture2WindowFree m (3 + j) (3 + t) n' := by
      intro j
      induction j with
      | zero =>
        intro _
        let U0 := (m - 1) * (m - 2 - t)
        have hU0_ge : 3 * m ^ 2 / 4 ≤ U0 := by
          have h1 : 3 * m ≤ 4 * (m - 1) := by omega
          have h2 : m ≤ 4 * (m - 2 - t) := by omega
          have hz : 3 * (m : ℤ) ^ 2 ≤ 4 * (U0 : ℤ) := by
            have hm_sub : m - 2 - t = m - (2 + t) := by omega
            dsimp only [U0]; rw [hm_sub]
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 + t ≤ m)]
            push_cast
            have ht_z : 160 * (4 * (t : ℤ) + 10) ≤ m := by exact_mod_cast ht_lin
            nlinarith
          have hnat : 3 * m ^ 2 ≤ 4 * U0 := by exact_mod_cast hz
          omega
        have hdiv : 64 * (m / 64) ≤ m := Nat.mul_div_le m 64
        have hinv : 32 * m * (m / 64) ≤ m ^ 2 / 2 := by
          have h1 : 2 * (32 * m * (m / 64)) ≤ m ^ 2 := by
            have := Nat.mul_le_mul_left m hdiv
            have hsq : m ^ 2 = m * m := by ring
            linarith
          omega
        have hLU_base : L_t + 32 * m * (m / 64) ^ (2 ^ 0) ≤ U0 := by
          simp only [pow_zero, pow_one]; omega
        refine ⟨U0, hLU_base, fun n' h1 h2 =>
          conjecture2WindowFree_of_slack m t n' (by omega) (hbase_cov n' h1 h2)⟩
      | succ j ih =>
        intro hj
        obtain ⟨U, hU_lb, hcovU⟩ := ih (by omega)
        let A : ℕ := (m / 64) ^ (2 ^ j)
        have hA_pos : 1 ≤ A := Nat.one_le_pow _ _ (Nat.div_pos (by omega) (by omega))
        have hgap : 32 * m * A ≤ U - L_t := by
          have hEq : 32 * m * (m / 64) ^ (2 ^ j) = 32 * m * A := rfl
          omega
        have hLU : L_t ≤ U := by omega
        let X : ℕ := (U - L_t) / (2 * m)
        have hX_lb : 16 * A ≤ X := by
          dsimp only [X]
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by nlinarith)
        have hX_ub : 2 * m * X ≤ U - L_t := Nat.mul_div_le _ _
        have hstep : (m + (3 + j) - 1) * (X - 1) + 1 ≤ U - L_t := by
          have hcoef : m + (3 + j) - 1 ≤ 2 * m := by omega
          have hmul : (m + (3 + j) - 1) * (X - 1) ≤ (2 * m) * (X - 1) :=
            Nat.mul_le_mul_right _ hcoef
          have hX1 : 2 * m * (X - 1) + 1 ≤ 2 * m * X := by
            have hsub : 2 * m * X = 2 * m * (X - 1) + 2 * m := by
              have : X = (X - 1) + 1 := by omega
              conv_lhs => rw [this]
              ring
            omega
          omega
        let U_next : ℕ := polygonalNumber (m + (3 + j) + 1) X + U
        refine ⟨U_next, ?_, ?_⟩
        · have h2t : 2 * tri X = X * (X - 1) := two_mul_tri X
          have hp : 2 * polygonalNumber (m + (3 + j) + 1) X =
              (m + 2 + j) * (X * (X - 1)) + 2 * X := by
            rw [polygonalNumber_eq_tri, show m + (3 + j) + 1 - 2 = m + 2 + j by omega]
            calc 2 * ((m + 2 + j) * tri X + X)
                = (m + 2 + j) * (2 * tri X) + 2 * X := by ring
              _ = (m + 2 + j) * (X * (X - 1)) + 2 * X := by rw [h2t]
          have hp_lb : 64 * m * A ^ 2 ≤ 2 * polygonalNumber (m + (3 + j) + 1) X := by
            have hX_pred : 15 * A ≤ X - 1 := by omega
            have hsq_lb : 240 * A ^ 2 ≤ X * (X - 1) := by
              have := Nat.mul_le_mul hX_lb hX_pred
              have hsq : (16 * A) * (15 * A) = 240 * A ^ 2 := by ring
              omega
            have hm_lb : m ≤ m + 2 + j := by omega
            have hmul_lb : m * (240 * A ^ 2) ≤ (m + 2 + j) * (X * (X - 1)) :=
              Nat.mul_le_mul hm_lb hsq_lb
            have hlin : 64 * m * A ^ 2 ≤ m * (240 * A ^ 2) := by
              have : 64 * (m * A ^ 2) ≤ 240 * (m * A ^ 2) := Nat.mul_le_mul_right _ (by omega)
              linarith
            omega
          have hA2 : A ^ 2 = (m / 64) ^ (2 ^ (j + 1)) := by
            dsimp only [A]; rw [← pow_mul, pow_succ]
          have hstep_lb : 32 * m * (m / 64) ^ (2 ^ (j + 1)) ≤ polygonalNumber (m + (3 + j) + 1) X := by
            rw [← hA2]
            have hmul_eq : 64 * m * A ^ 2 = 2 * (32 * m * A ^ 2) := by ring
            omega
          dsimp only [U_next]; omega
        · exact conjecture2_buffer_extend m (3 + j) (3 + t) L_t U X (by omega) (by omega) (by omega)
            hLU hstep hcovU
    obtain ⟨U_t, hUt_lb, hcov_t⟩ := htower t le_rfl
    exact conjecture2At_of_windowFree (hcov_t n (by omega) (by omega))

/- Part 5: Direct `OeisA160324.conjecture1` (`0 < a n`) Bridge Corollaries -/

/-- Exact unpacking of `Conjecture4At 3 n` into Sun's `conjecture1` existential form:
`x² + p₅(y) + p₆(z) = n`. -/
theorem conjecture1_exists_of_conjecture4At_three (n : ℕ) (h : Conjecture4At 3 n) :
    ∃ x y z : ℕ, x ^ 2 + pentagonal y + hexagonal z = n := by
  obtain ⟨x, y, z, r, hr, hsum⟩ := h
  have hr0 : r = 0 := by omega
  subst hr0
  have hp4 : polygonalNumber 4 x = x ^ 2 := by
    rw [polygonalNumber_eq_tri]
    have ht := two_mul_tri x
    rcases x with _ | x'
    · simp [tri_zero]
    · have : (4 - 2) * tri (x' + 1) + (x' + 1) = (x' + 1) * x' + (x' + 1) := by
        show 2 * tri (x' + 1) + (x' + 1) = (x' + 1) * x' + (x' + 1)
        simpa [Nat.add_sub_cancel] using congrArg (· + (x' + 1)) ht
      rw [this]; ring
  refine ⟨x, y, z, ?_⟩
  change x ^ 2 + polygonalNumber 5 y + polygonalNumber 6 z = n
  rw [← hp4]
  simpa using hsum.symm

/-- Direct bridge from `Conjecture4At 3 n` to the upstream `OeisA160324.conjecture1`
target `0 < a n`. -/
theorem conjecture1_of_conjecture4At_three (n : ℕ) (h : Conjecture4At 3 n) :
    0 < a n := by
  obtain ⟨x, y, z, heq⟩ := conjecture1_exists_of_conjecture4At_three n h
  have hy_sq : y ^ 2 ≤ pentagonal y := by
    change y ^ 2 ≤ polygonalNumber 5 y
    rw [polygonalNumber_eq_tri]
    have ht := two_mul_tri y
    rcases y with _ | y'
    · simp [tri_zero]
    · have ht' : 2 * tri (y' + 1) = (y' + 1) * y' := by simpa [Nat.add_sub_cancel] using ht
      show (y' + 1) ^ 2 ≤ 3 * tri (y' + 1) + (y' + 1)
      nlinarith
  have hz_sq : z ^ 2 ≤ hexagonal z := by
    change z ^ 2 ≤ polygonalNumber 6 z
    rw [polygonalNumber_eq_tri]
    have ht := two_mul_tri z
    rcases z with _ | z'
    · simp [tri_zero]
    · have ht' : 2 * tri (z' + 1) = (z' + 1) * z' := by simpa [Nat.add_sub_cancel] using ht
      show (z' + 1) ^ 2 ≤ 4 * tri (z' + 1) + (z' + 1)
      nlinarith
  have hx_mem : x ∈ Finset.range (n.sqrt + 2) :=
    Finset.mem_range.mpr (by have := Nat.le_sqrt.mpr (show x * x ≤ n by nlinarith); omega)
  have hy_mem : y ∈ Finset.range (n.sqrt + 2) :=
    Finset.mem_range.mpr (by have := Nat.le_sqrt.mpr (show y * y ≤ n by nlinarith); omega)
  have hz_mem : z ∈ Finset.range (n.sqrt + 2) :=
    Finset.mem_range.mpr (by have := Nat.le_sqrt.mpr (show z * z ≤ n by nlinarith); omega)
  unfold a
  dsimp only
  have h1 : 1 ≤ ∑ z' ∈ Finset.range (n.sqrt + 2),
      if x ^ 2 + pentagonal y + hexagonal z' = n then 1 else 0 := by
    have hle := Finset.single_le_sum
      (f := fun z' => if x ^ 2 + pentagonal y + hexagonal z' = n then 1 else 0)
      (fun _ _ => Nat.zero_le _) hz_mem
    simpa [heq] using hle
  have h2 : 1 ≤ ∑ y' ∈ Finset.range (n.sqrt + 2),
      ∑ z' ∈ Finset.range (n.sqrt + 2),
        if x ^ 2 + pentagonal y' + hexagonal z' = n then 1 else 0 :=
    le_trans h1 (Finset.single_le_sum
      (f := fun y' => ∑ z' ∈ Finset.range (n.sqrt + 2),
        if x ^ 2 + pentagonal y' + hexagonal z' = n then 1 else 0)
      (fun _ _ => Nat.zero_le _) hy_mem)
  have h3 : 1 ≤ ∑ x' ∈ Finset.range (n.sqrt + 2),
      ∑ y' ∈ Finset.range (n.sqrt + 2),
        ∑ z' ∈ Finset.range (n.sqrt + 2),
          if x' ^ 2 + pentagonal y' + hexagonal z' = n then 1 else 0 :=
    le_trans h2 (Finset.single_le_sum
      (f := fun x' => ∑ y' ∈ Finset.range (n.sqrt + 2),
        ∑ z' ∈ Finset.range (n.sqrt + 2),
          if x' ^ 2 + pentagonal y' + hexagonal z' = n then 1 else 0)
      (fun _ _ => Nat.zero_le _) hx_mem)
  omega

/-- Unconditional positive-density progression for Sun's `conjecture1` (`d = 49`,
density `1/2401`). -/
theorem conjecture1_pos_density_49 (k : ℕ) : 0 < a (2401 * k + 400) :=
  conjecture1_of_conjecture4At_three _ (conjecture4_m3_pos_density_49 k)

/-- Unconditional positive-density progression for Sun's `conjecture1` (`d = 35`,
density `1/1225`). -/
theorem conjecture1_pos_density_35 (k : ℕ) : 0 < a (1225 * k + 204) :=
  conjecture1_of_conjecture4At_three _ (conjecture4_m3_pos_density_35 k)

end OeisA160324
