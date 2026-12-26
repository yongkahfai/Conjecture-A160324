module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Tactic

/-!
# Legendre's Three-Square Theorem and Gauss's Eureka Theorem

Standalone, self-contained Mathlib4 PR candidate formalizing Legendre's three-square
theorem (N = x² + y² + z² ↔ N ≠ 4^a (8b + 7)) and Gauss's Eureka theorem via Ankeny's
(1957) geometry-of-numbers proof.

## Main results

* SumThreeSquares.unimodular_two_exists_orthonormal: unimodular reduction of positive-definite
  symmetric 2 × 2 integer matrices of determinant 1.
* SumThreeSquares.unimodular_three_represents_sq: every positive-definite unimodular symmetric
  3 × 3 integer form is integrally equivalent to I₃ (Minkowski convex body theorem + PID split).
* SumThreeSquares.sum_three_squares_of_mod_eight_eq_three: N ≡ 3 (mod 8) is a sum of 3 squares.
* SumThreeSquares.sum_three_squares_of_two_mul_odd: 2M (M odd) is a sum of 3 squares.
* SumThreeSquares.sum_three_squares_of_mod_eight_eq_one_or_five: N ≡ 1, 5 (mod 8) is a sum of 3 squares.
* SumThreeSquares.legendre_sum_three_squares_int_iff: full Legendre theorem over ℤ.
* SumThreeSquares.legendre_sum_three_squares_iff: full Legendre theorem over ℕ.
* SumThreeSquares.gauss_eureka: every natural number is a sum of three triangular numbers.

## References

* N. C. Ankeny, *Sums of three squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.

## Author

Jeff Yong Kah Fai (杨家辉) (yongkahfai) — Apache-2.0
-/

@[expose] public section

namespace SumThreeSquares

open scoped Matrix

open Matrix MeasureTheory

/-! ### Part 1: Unimodular reduction of `2 × 2` symmetric forms -/

private lemma det_two_eq (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  simp [Matrix.det_fin_two]

private lemma unimodular_two_aux :
    ∀ n : ℕ, ∀ B : Matrix (Fin 2) (Fin 2) ℤ,
      2 * (B 0 0 + B 1 1).toNat + (if B 0 0 > B 1 1 then 1 else 0) = n →
      B 0 1 = B 1 0 →
      0 < B 0 0 → 0 < B 1 1 →
      B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 →
      ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧ Uᵀ * B * U = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hn hsym ha hc hdet
    set a := B 0 0
    set b := B 0 1
    set c := B 1 1
    have hb_eq : B 1 0 = b := hsym.symm
    have hdet' : a * c - b * b = 1 := by simpa [a, b, c, hb_eq] using hdet
    by_cases hswap : a > c
    · let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
      let B' : Matrix (Fin 2) (Fin 2) ℤ := Sᵀ * B * S
      have hB'00 : B' 0 0 = c := by
        simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, c]
      have hB'11 : B' 1 1 = a := by
        simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, a]
      have hB'01 : B' 0 1 = b := by
        simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, hb_eq]
      have hB'10 : B' 1 0 = b := by
        simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, b]
      have hlt : 2 * (B' 0 0 + B' 1 1).toNat + (if B' 0 0 > B' 1 1 then 1 else 0) < n := by
        rw [hB'00, hB'11]
        have hnot : ¬ (c > a) := by omega
        simp only [hnot, hswap, ↓reduceIte] at hn ⊢
        omega
      obtain ⟨U', hU'det, hU'eq⟩ :=
        ih _ hlt B' rfl (by rw [hB'01, hB'10]) (by omega) (by omega)
          (by rw [hB'00, hB'11, hB'01, hB'10]; linarith)
      refine ⟨S * U', ?_, ?_⟩
      · have hSdet : S.det = -1 := by simp [S, Matrix.det_fin_two]
        rw [Matrix.det_mul, hSdet, neg_one_mul, Int.natAbs_neg]
        exact hU'det
      · calc
          (S * U')ᵀ * B * (S * U') = U'ᵀ * (Sᵀ * B * S) * U' := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := hU'eq
    · have hac : a ≤ c := le_of_not_gt hswap
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by nlinarith
        have hc1 : c = 1 := by nlinarith
        refine ⟨1, by simp, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [a, b, c, ha1, hc1, hb0, hb_eq]
      · have h2b : a < 2 * |b| := by
          by_contra hle
          push Not at hle
          have hsq : 4 * b * b ≤ a * a := by
            have h1 : (2 * |b|) ^ 2 ≤ a ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle 2
            have habs : |b| ^ 2 = b ^ 2 := sq_abs b
            nlinarith
          have hb_pos : 1 ≤ b * b := by
            rcases lt_or_gt_of_ne hb0 with hlt | hgt <;> nlinarith
          nlinarith
        let s : ℤ := if 0 < b then -1 else 1
        have hsb : s * b = -|b| := by
          by_cases hbp : 0 < b
          · simp [s, hbp, abs_of_pos hbp]
          · have hbn : b < 0 := lt_of_le_of_ne (le_of_not_gt hbp) hb0
            simp [s, hbp, abs_of_neg hbn]
        have hs2 : s * s = 1 := by by_cases hbp : 0 < b <;> simp [s, hbp]
        let E : Matrix (Fin 2) (Fin 2) ℤ := !![1, s; 0, 1]
        let B' : Matrix (Fin 2) (Fin 2) ℤ := Eᵀ * B * E
        have hB'00 : B' 0 0 = a := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a]
        have hB'01 : B' 0 1 = s * a + b := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b]
          ring
        have hB'10 : B' 1 0 = s * a + b := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b, hb_eq]
        have hB'11 : B' 1 1 = a + 2 * s * b + c := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, hb_eq]
          have : s ^ 2 = 1 := by rw [sq]; exact hs2
          linear_combination a * this
        have hdetB' : B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0 = 1 := by
          rw [hB'00, hB'11, hB'01, hB'10]
          linear_combination hdet' - a * a * hs2
        have hB'11_pos : 0 < B' 1 1 := by
          by_contra hle
          push Not at hle
          have hB'00_pos : 0 < B' 0 0 := by rw [hB'00]; exact ha
          have h1 : B' 0 0 * B' 1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hB'00_pos) hle
          have hsq : 0 ≤ B' 0 1 * B' 1 0 := by rw [hB'10, ← hB'01]; exact mul_self_nonneg _
          linarith
        have hB'11_lt : B' 1 1 < c := by
          rw [hB'11]
          linarith
        have hlt : 2 * (B' 0 0 + B' 1 1).toNat + (if B' 0 0 > B' 1 1 then 1 else 0) < n := by
          rw [hB'00]
          simp only [hswap, ↓reduceIte] at hn
          split_ifs <;> omega
        obtain ⟨U', hU'det, hU'eq⟩ :=
          ih _ hlt B' rfl (by rw [hB'01, hB'10]) (by rw [hB'00]; exact ha) hB'11_pos hdetB'
        refine ⟨E * U', ?_, ?_⟩
        · have hEdet : E.det = 1 := by simp [E, Matrix.det_fin_two]
          rw [Matrix.det_mul, hEdet, one_mul]
          exact hU'det
        · calc
            (E * U')ᵀ * B * (E * U') = U'ᵀ * (Eᵀ * B * E) * U' := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = 1 := hU'eq

theorem unimodular_two_exists_orthonormal (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : Bᵀ = B) (ha : 0 < B 0 0) (hc : 0 < B 1 1) (hdet : B.det = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧ Uᵀ * B * U = 1 := by
  have h01 : B 0 1 = B 1 0 := by
    have := congr_fun (congr_fun hsym 1) 0
    simpa [Matrix.transpose_apply] using this
  have hdet' : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by rwa [det_two_eq] at hdet
  exact unimodular_two_aux _ B rfl h01 ha hc hdet'

/-! ### Part 2: Minkowski convex body step for `3 × 3` unimodular forms -/

theorem unimodular_three_exists_unit
    (A : Matrix (Fin 3) (Fin 3) ℤ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hLdet : |L.det| = 1)
    (hgram : ∀ v : Fin 3 → ℤ,
      ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) = ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ v ⬝ᵥ A.mulVec v = 1 := by
  have hdet_ne : L.det ≠ 0 := fun h0 => by simp [h0] at hLdet
  have hunit : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet_ne
  let eL : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' L) (Matrix.toLin' L⁻¹)
      (LinearMap.ext fun x => funext fun i => by
        have h : (L * L⁻¹).mulVec x i = x i := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using h)
      (LinearMap.ext fun x => funext fun i => by
        have h : (L⁻¹ * L).mulVec x i = x i := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using h)
  let b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := (Pi.basisFun ℝ (Fin 3)).map eL
  have hmat : Matrix.of b = Lᵀ := by
    ext j i
    simp [b, eL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply,
      Matrix.transpose_apply, Pi.single_apply]
  let Λ : AddSubgroup (Fin 3 → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let F : Set (Fin 3 → ℝ) := ZSpan.fundamentalDomain b
  have hfund : IsAddFundamentalDomain Λ F volume := ZSpan.isAddFundamentalDomain' b volume
  have hF_vol : volume F = 1 := by
    rw [show F = ZSpan.fundamentalDomain b from rfl, ZSpan.volume_fundamentalDomain, hmat,
      Matrix.det_transpose, hLdet, ENNReal.ofReal_one]
  let s : Set (Fin 3 → ℝ) :=
    (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    change WithLp.toLp 2 (-x) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)
    have hx' : ‖WithLp.toLp 2 x‖ < Real.sqrt 2 := by simpa [s, Metric.mem_ball, dist_zero_right] using hx
    rw [Metric.mem_ball, dist_zero_right]
    have hneg : WithLp.toLp 2 (-x) = -WithLp.toLp 2 x := rfl
    rw [hneg, norm_neg]
    exact hx'
  have hs_conv : Convex ℝ s :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)).linear_preimage
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hs_vol : volume s = ENNReal.ofReal (Real.sqrt 2) ^ 3 *
      ENNReal.ofReal (Real.sqrt Real.pi ^ 3 / Real.Gamma (3 / 2 + 1)) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2))
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
    rw [show s = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2) from rfl, hmp]
    simpa using EuclideanSpace.volume_ball (Fin 3) (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)
  have hvol_gt : volume F * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF_vol, one_mul, hs_vol, Module.finrank_pi, Fintype.card_fin]
    have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num)]
      have hhalf : ((3 : ℝ) / 2) = 1 / 2 + 1 := by norm_num
      rw [hhalf, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hball_val : Real.sqrt 2 ^ 3 * (Real.sqrt Real.pi ^ 3 / Real.Gamma (3 / 2 + 1)) =
        8 * Real.sqrt 2 * Real.pi / 3 := by
      rw [hgamma]
      have hpi2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
      have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [ne_of_gt hsqpi_pos]
      nlinarith
    have hgt_real : (8 : ℝ) < 8 * Real.sqrt 2 * Real.pi / 3 := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith
    rw [← ENNReal.ofReal_pow (le_of_lt hsq2_pos),
      ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hsq2_pos) 3), hball_val]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt_real
  have : Countable Λ := by
    have hsurj : Function.Surjective (fun v : Fin 3 → ℤ =>
        (⟨∑ i : Fin 3, v i • b i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, rfl⟩)⟩ : Λ)) := by
      rintro ⟨y, hy⟩
      have hy' : y ∈ Submodule.span ℤ (Set.range b) := hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨v, hv⟩ := hy'
      exact ⟨v, Subtype.ext hv⟩
    exact hsurj.countable
  obtain ⟨x, hx_ne, hx_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hs_symm hs_conv hvol_gt
  have hx_span : (x : Fin 3 → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.property
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨v, hv_eq⟩ := hx_span
  have hLv_eq : L.mulVec (fun j => (v j : ℝ)) = (x : Fin 3 → ℝ) := by
    rw [← hv_eq]
    ext i
    simp [b, eL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply, mul_comm]
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hx_ne
    apply Subtype.ext
    change (x : Fin 3 → ℝ) = 0
    rw [← hv_eq, h0]
    simp
  have hnorm_lt : ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2 < 2 := by
    rw [hLv_eq]
    have hx_ball : ‖WithLp.toLp 2 (x : Fin 3 → ℝ)‖ < Real.sqrt 2 := by
      simpa [s, Metric.mem_ball, dist_zero_right] using hx_mem
    have hsq : ‖WithLp.toLp 2 (x : Fin 3 → ℝ)‖ ^ 2 < (Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hx_ball (norm_nonneg _) (by norm_num)
    rw [Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hquad_pos : 0 < ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
    have hLv_ne : L.mulVec (fun j => (v j : ℝ)) ≠ 0 := by
      intro h0
      have hv_real : (fun j : Fin 3 => (v j : ℝ)) = 0 := by
        have hmul := congr_arg L⁻¹.mulVec h0
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hmul
      apply hv_ne
      ext j
      have hj : (v j : ℝ) = 0 := by simpa using congr_fun hv_real j
      exact_mod_cast hj
    obtain ⟨i, hi⟩ : ∃ i, L.mulVec (fun j => (v j : ℝ)) i ≠ 0 := Function.ne_iff.mp hLv_ne
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hlt2 : v ⬝ᵥ A.mulVec v < 2 := by
    have : ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) < (2 : ℝ) := by rw [hgram v]; exact hnorm_lt
    exact_mod_cast this
  have hgt0 : 0 < v ⬝ᵥ A.mulVec v := by
    have : (0 : ℝ) < ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) := by rw [hgram v]; exact hquad_pos
    exact_mod_cast this
  exact ⟨v, hv_ne, by omega⟩

/-! ### Part 3: Unimodular `3 × 3` symmetric forms are equivalent to `I₃` over `ℤ` -/

private lemma int_eq_one_or_neg_one_of_natAbs_eq_one {z : ℤ} (h : z.natAbs = 1) :
    z = 1 ∨ z = -1 := by omega

private lemma int_natAbs_eq_one_of_isUnit {z : ℤ} (h : IsUnit z) : z.natAbs = 1 := by
  rcases Int.isUnit_iff.mp h with rfl | rfl <;> rfl

theorem unimodular_three_represents_sq
    (A : Matrix (Fin 3) (Fin 3) ℤ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : Aᵀ = A) (hAdet : A.det = 1) (hLdet : |L.det| = 1)
    (hgram : ∀ v : Fin 3 → ℤ,
      ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) = ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2)
    (w : Fin 3 → ℤ) :
    ∃ x y z : ℤ, w ⬝ᵥ A.mulVec w = x ^ 2 + y ^ 2 + z ^ 2 := by
  obtain ⟨v₁, _hv₁_ne, hv₁_one⟩ := unimodular_three_exists_unit A L hLdet hgram
  let φ : (Fin 3 → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun u => v₁ ⬝ᵥ A.mulVec u
      map_add' := fun u₁ u₂ => by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun r u => by
        change v₁ ⬝ᵥ A.mulVec (r • u) = r * (v₁ ⬝ᵥ A.mulVec u)
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] }
  have hφv₁ : φ v₁ = 1 := hv₁_one
  let K : Submodule ℤ (Fin 3 → ℤ) := LinearMap.ker φ
  let splitEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] ℤ × K :=
    { toFun := fun u => (φ u, ⟨u - φ u • v₁, by
        show φ (u - φ u • v₁) = 0
        rw [map_sub, map_smul, hφv₁, smul_eq_mul, mul_one, sub_self]⟩)
      invFun := fun p => p.1 • v₁ + (p.2 : Fin 3 → ℤ)
      map_add' := fun u₁ u₂ => by
        apply Prod.ext
        · exact map_add φ u₁ u₂
        · apply Subtype.ext
          change (u₁ + u₂) - φ (u₁ + u₂) • v₁ = (u₁ - φ u₁ • v₁) + (u₂ - φ u₂ • v₁)
          rw [map_add, add_smul]
          ext i; simp; ring
      map_smul' := fun r u => by
        apply Prod.ext
        · exact map_smul φ r u
        · apply Subtype.ext
          change (r • u) - φ (r • u) • v₁ = r • (u - φ u • v₁)
          rw [map_smul]
          ext i; simp; ring
      left_inv := fun u => by simp
      right_inv := fun ⟨k, ⟨u, hu⟩⟩ => by
        have hφu : φ u = 0 := hu
        apply Prod.ext
        · change φ (k • v₁ + u) = k
          rw [map_add, map_smul, hφv₁, hφu, smul_eq_mul, mul_one, add_zero]
        · apply Subtype.ext
          change (k • v₁ + u) - φ (k • v₁ + u) • v₁ = u
          rw [map_add, map_smul, hφv₁, hφu, smul_eq_mul, mul_one, add_zero]
          ext i; simp }
  have hK_finrank : Module.finrank ℤ K = 2 := by
    have hrank := LinearEquiv.finrank_eq splitEquiv
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrank
    omega
  let bK : Module.Basis (Fin 2) ℤ K := (Module.Free.chooseBasis ℤ K).reindex
    (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hK_finrank]))
  let e₀ : Fin 3 → ℤ := (bK 0 : Fin 3 → ℤ)
  let e₁ : Fin 3 → ℤ := (bK 1 : Fin 3 → ℤ)
  -- Explicit 3×3 matrix U₀ with columns v₁, e₀, e₁
  let U₀ : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
    match j with
    | 0 => v₁ i
    | 1 => e₀ i
    | 2 => e₁ i
  -- Explicit inverse V₀ of U₀ using splitEquiv and bK.repr
  let V₀ : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
    let p := splitEquiv (Pi.single j 1)
    match i with
    | 0 => p.1
    | 1 => bK.repr p.2 0
    | 2 => bK.repr p.2 1
  have hU₀_mul_V₀ : U₀ * V₀ = 1 := by
    ext i j
    have hrep := splitEquiv.left_inv (Pi.single j (1 : ℤ))
    set p := splitEquiv (Pi.single j (1 : ℤ))
    have hsumK : (p.2 : Fin 3 → ℤ) = bK.repr p.2 0 • e₀ + bK.repr p.2 1 • e₁ := by
      have h := bK.sum_repr p.2
      rw [Fin.sum_univ_two] at h
      have hval := congr_arg Subtype.val h
      simpa [e₀, e₁] using hval.symm
    have hcomb : p.1 • v₁ + bK.repr p.2 0 • e₀ + bK.repr p.2 1 • e₁ = Pi.single j (1 : ℤ) := by
      rw [add_assoc, ← hsumK]
      exact hrep
    have hi := congr_fun hcomb i
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [U₀, V₀, Matrix.one_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hi
    linarith
  have hU₀_det : U₀.det.natAbs = 1 := by
    have hmul : U₀.det * V₀.det = 1 := by rw [← Matrix.det_mul, hU₀_mul_V₀, Matrix.det_one]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hU₀_col0 : ∀ i, U₀ i 0 = v₁ i := fun _ => rfl
  have hU₀_col1 : ∀ i, U₀ i 1 = e₀ i := fun _ => rfl
  have hU₀_col2 : ∀ i, U₀ i 2 = e₁ i := fun _ => rfl
  let G : Matrix (Fin 3) (Fin 3) ℤ := U₀ᵀ * A * U₀
  have hG_sym : Gᵀ = G := by
    simp [G, Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  have hG00 : G 0 0 = 1 := by
    have : G 0 0 = v₁ ⬝ᵥ A.mulVec v₁ := by
      simp [G, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col0,
        Finset.mul_sum, mul_assoc]
    rw [this, hv₁_one]
  have hG01 : G 0 1 = 0 := by
    have : G 0 1 = φ e₀ := by
      simp [G, φ, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col0, hU₀_col1,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact (bK 0).property
  have hG02 : G 0 2 = 0 := by
    have : G 0 2 = φ e₁ := by
      simp [G, φ, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col0, hU₀_col2,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact (bK 1).property
  have hG10 : G 1 0 = 0 := by
    have := congr_fun (congr_fun hG_sym 0) 1; simpa [hG01] using this
  have hG20 : G 2 0 = 0 := by
    have := congr_fun (congr_fun hG_sym 0) 2; simpa [hG02] using this
  let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => G i.succ j.succ
  have hB_sym : Bᵀ = B := by
    ext i j
    change G j.succ i.succ = G i.succ j.succ
    have := congr_fun (congr_fun hG_sym i.succ) j.succ
    simpa [Matrix.transpose_apply] using this
  have hG_det : G.det = 1 := by
    rw [show G = U₀ᵀ * A * U₀ from rfl, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hAdet, mul_one]
    rcases int_eq_one_or_neg_one_of_natAbs_eq_one hU₀_det with h | h <;> simp [h]
  have hB_det : B.det = 1 := by
    have hdet_eq : G.det = B.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [B, hG00, hG01, hG02, hG10, hG20]
    linarith
  have hpos_vec : ∀ u : Fin 3 → ℤ, u ≠ 0 → 0 < u ⬝ᵥ A.mulVec u := by
    intro u hu
    have hdet_ne : L.det ≠ 0 := fun h0 => by simp [h0] at hLdet
    have hunitL : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hLu_ne : L.mulVec (fun j => (u j : ℝ)) ≠ 0 := by
      intro h0
      have hreal : (fun j : Fin 3 => (u j : ℝ)) = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitL] using congr_arg L⁻¹.mulVec h0
      apply hu; ext j
      have hj : (u j : ℝ) = 0 := congr_fun hreal j
      exact_mod_cast hj
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hLu_ne
    have hreal_pos : (0 : ℝ) < ((u ⬝ᵥ A.mulVec u : ℤ) : ℝ) := by
      rw [hgram u]
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    exact_mod_cast hreal_pos
  have he₀_ne : e₀ ≠ 0 := fun h0 => (bK.ne_zero 0) (Subtype.ext h0)
  have he₁_ne : e₁ ≠ 0 := fun h0 => (bK.ne_zero 1) (Subtype.ext h0)
  have hB00_pos : 0 < B 0 0 := by
    have : B 0 0 = e₀ ⬝ᵥ A.mulVec e₀ := by
      simp [B, G, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col1,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact hpos_vec e₀ he₀_ne
  have hB11_pos : 0 < B 1 1 := by
    have : B 1 1 = e₁ ⬝ᵥ A.mulVec e₁ := by
      simp [B, G, Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₀_col2,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact hpos_vec e₁ he₁_ne
  obtain ⟨U₂, hU₂_det, hU₂_eq⟩ := unimodular_two_exists_orthonormal B hB_sym hB00_pos hB11_pos hB_det
  let U₁ : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0;
       0, U₂ 0 0, U₂ 0 1;
       0, U₂ 1 0, U₂ 1 1]
  have hU₁_det : U₁.det.natAbs = 1 := by
    have : U₁.det = U₂.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [U₁]
    rw [this]; exact hU₂_det
  have hU₁_orth : U₁ᵀ * G * U₁ = 1 := by
    ext i j
    have h00 : (U₂ᵀ * B * U₂) 0 0 = 1 := congr_fun (congr_fun hU₂_eq 0) 0
    have h01 : (U₂ᵀ * B * U₂) 0 1 = 0 := congr_fun (congr_fun hU₂_eq 0) 1
    have h10 : (U₂ᵀ * B * U₂) 1 0 = 0 := congr_fun (congr_fun hU₂_eq 1) 0
    have h11 : (U₂ᵀ * B * U₂) 1 1 = 1 := congr_fun (congr_fun hU₂_eq 1) 1
    have exp : ∀ r c : Fin 2, (U₂ᵀ * B * U₂) r c =
        (U₂ 0 r * B 0 0 + U₂ 1 r * B 1 0) * U₂ 0 c +
        (U₂ 0 r * B 0 1 + U₂ 1 r * B 1 1) * U₂ 1 c := fun r c => by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      rfl
    rw [exp 0 0] at h00; rw [exp 0 1] at h01; rw [exp 1 0] at h10; rw [exp 1 1] at h11
    fin_cases i <;> fin_cases j <;>
      simp [U₁, Matrix.mul_apply, Fin.sum_univ_three,
        hG00, hG01, hG02, hG10, hG20]
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  let U : Matrix (Fin 3) (Fin 3) ℤ := U₀ * U₁
  have hU_det : U.det.natAbs = 1 := by
    rw [Matrix.det_mul, Int.natAbs_mul, hU₀_det, hU₁_det, mul_one]
  have hU_unit : IsUnit U.det := Int.isUnit_iff.mpr (int_eq_one_or_neg_one_of_natAbs_eq_one hU_det)
  have hU_orth : Uᵀ * A * U = 1 := by
    calc
      (U₀ * U₁)ᵀ * A * (U₀ * U₁) = U₁ᵀ * (U₀ᵀ * A * U₀) * U₁ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := hU₁_orth
  let y : Fin 3 → ℤ := U⁻¹.mulVec w
  have hw_eq : U.mulVec y = w := by
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU_unit]
  refine ⟨y 0, y 1, y 2, ?_⟩
  calc
    w ⬝ᵥ A.mulVec w = (U.mulVec y) ⬝ᵥ A.mulVec (U.mulVec y) := by rw [hw_eq]
    _ = y ⬝ᵥ (Uᵀ * A * U).mulVec y := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
      ring
    _ = y ⬝ᵥ y := by rw [hU_orth, Matrix.one_mulVec]
    _ = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]

/-! ### Part 4: Ankeny's 1957 auxiliary prime and Gram matrix for squarefree `m ≡ 3 (mod 8)` -/

private lemma modEq_coprime_left {a b n : ℕ} (h : a ≡ b [MOD n]) :
    a.Coprime n ↔ b.Coprime n := by
  have h1 : ∀ x y : ℕ, x ≡ y [MOD n] → x.Coprime n → y.Coprime n := by
    intro x y hxy hx
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hg_n : y.gcd n ∣ n := Nat.gcd_dvd_right y n
    have hg_y : y.gcd n ∣ y := Nat.gcd_dvd_left y n
    have hg_x : y.gcd n ∣ x := (Nat.ModEq.dvd_iff (hxy.of_dvd hg_n) (dvd_refl _)).mpr hg_y
    exact (Nat.dvd_gcd hg_x hg_n).trans (by rw [Nat.coprime_iff_gcd_eq_one.mp hx])
  exact ⟨h1 a b h, h1 b a h.symm⟩

private lemma chi4_one_or_neg_one {p : ℕ} (hp : p % 2 = 1) :
    ZMod.χ₄ p = 1 ∨ ZMod.χ₄ p = -1 := by
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h <;> rw [ZMod.χ₄_nat_mod_four, h] <;> decide

private lemma exists_nat_modEq_jacobi_neg_two :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime ∧ p % 2 = 1) → ps.Nodup →
      ∃ a : ℕ, a % 8 = 1 ∧ a.Coprime (8 * ps.prod) ∧
        ∀ p ∈ ps, jacobiSym (a : ℤ) p = jacobiSym (-2 : ℤ) p
  | [], _, _ => ⟨1, by norm_num, by norm_num, by simp⟩
  | p :: rest, hprimes, hnodup => by
    have ⟨hp_prime, hp_odd⟩ := hprimes p (by simp)
    have hrest_primes : ∀ q ∈ rest, q.Prime ∧ q % 2 = 1 :=
      fun q hq => hprimes q (by simp [hq])
    have ⟨hp_not_mem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨a₀, ha₀_8, ha₀_cop, ha₀_jac⟩ :=
      exists_nat_modEq_jacobi_neg_two rest hrest_primes hrest_nodup
    have : Fact p.Prime := ⟨hp_prime⟩
    have hneg2_ne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ (-2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
      have hdvd2 : p ∣ 2 := Int.ofNat_dvd.mp (by simpa using hdvd.neg_right)
      have := Nat.le_of_dvd (by norm_num) hdvd2
      have := hp_prime.two_le
      omega
    have hleg_cases := legendreSym.eq_one_or_neg_one p hneg2_ne0
    have ⟨c, hc_cop, hc_jac⟩ :
        ∃ c : ℕ, c.Coprime p ∧ jacobiSym (c : ℤ) p = jacobiSym (-2 : ℤ) p := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      rcases hleg_cases with h1 | hm1
      · refine ⟨1, Nat.coprime_one_left p, ?_⟩
        rw [h1]; simp [jacobiSym.one_left]
      · have hnr : ∃ x : ZMod p, ¬ IsSquare x := by
          by_contra hall
          push Not at hall
          have hnot_inj : ¬ Function.Injective (fun x : ZMod p => x ^ 2) := by
            intro hinj
            have h1neg : (1 : ZMod p) ^ 2 = (-1 : ZMod p) ^ 2 := by ring
            have heq : (1 : ZMod p) = -1 := hinj h1neg
            have h20 : (2 : ZMod p) = 0 := by
              have := congr_arg (· + 1) heq
              simpa [one_add_one_eq_two] using this
            have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
            have := Nat.le_of_dvd (by norm_num) hdvd2
            have := hp_prime.two_le; omega
          have hlt : (Finset.univ.image (fun x : ZMod p => x ^ 2)).card <
              (Finset.univ : Finset (ZMod p)).card := by
            by_contra hge
            push Not at hge
            have hsurj_eq := Finset.card_image_le (s := Finset.univ) (f := fun x : ZMod p => x ^ 2)
            have heq_card : (Finset.univ.image (fun x : ZMod p => x ^ 2)).card =
                (Finset.univ : Finset (ZMod p)).card := le_antisymm hsurj_eq hge
            have hinj_on := Finset.injOn_of_card_image_eq heq_card
            exact hnot_inj (fun x y hxy => hinj_on (Finset.mem_univ x) (Finset.mem_univ y) hxy)
          have hge : (Finset.univ : Finset (ZMod p)).card ≤
              (Finset.univ.image (fun x : ZMod p => x ^ 2)).card := by
            refine Finset.card_le_card ?_
            intro y _
            obtain ⟨z, hz⟩ := hall y
            exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, by rw [sq]; exact hz.symm⟩
          omega
        obtain ⟨x, hx⟩ := hnr
        refine ⟨x.val, ?_, ?_⟩
        · have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ IsSquare.zero)
          have hnd : ¬ p ∣ x.val := fun hd => hx0 (by
            have := (ZMod.natCast_eq_zero_iff x.val p).mpr hd
            simpa using this)
          exact (hp_prime.coprime_iff_not_dvd.mpr hnd).symm
        · rw [hm1, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
          simpa using hx
    have hcop_mod : (8 * rest.prod).Coprime p := by
      refine Nat.Coprime.mul_left ?_ ?_
      · have h2p : Nat.Coprime 2 p :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by
            intro hd; have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
        simpa using h2p.pow_left 3
      · rw [Nat.coprime_list_prod_left_iff]
        intro q hq
        have hqp : q ≠ p := fun heq => hp_not_mem (heq ▸ hq)
        exact (Nat.coprime_primes (hrest_primes q hq).1 hp_prime).mpr hqp
    let crt := Nat.chineseRemainder hcop_mod a₀ c
    refine ⟨crt.val, ?_, ?_, ?_⟩
    · have hmod8 : crt.val % 8 = a₀ % 8 := crt.property.1.of_dvd ⟨rest.prod, rfl⟩
      omega
    · rw [List.prod_cons, show 8 * (p * rest.prod) = (8 * rest.prod) * p by ring]
      exact Nat.Coprime.mul_right
        ((modEq_coprime_left crt.property.1).mpr ha₀_cop)
        ((modEq_coprime_left crt.property.2).mpr hc_cop)
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq_rest
      · rw [← hc_jac]
        exact jacobiSym.mod_left' (by exact_mod_cast crt.property.2)
      · rw [← ha₀_jac q hq_rest]
        have hq_dvd : q ∣ 8 * rest.prod := dvd_mul_of_dvd_right (List.dvd_prod hq_rest) 8
        have hmod : crt.val ≡ a₀ [MOD q] := crt.property.1.of_dvd hq_dvd
        exact jacobiSym.mod_left' (by exact_mod_cast hmod)

private lemma exists_sq_modEq_neg_one_of_primes :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime ∧ p % 2 = 1) → ps.Nodup →
      ∀ (k : ℤ), (∀ p ∈ ps, jacobiSym k p = 1) →
        ∃ t : ℤ, (ps.prod : ℤ) ∣ (t ^ 2 - k)
  | [], _, _, _, _ => ⟨0, by simp⟩
  | p :: rest, hprimes, hnodup, k, hjac => by
    have ⟨hp_prime, _hp_odd⟩ := hprimes p (by simp)
    have ⟨hp_not_mem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hrest_primes : ∀ q ∈ rest, q.Prime ∧ q % 2 = 1 :=
      fun q hq => hprimes q (by simp [hq])
    obtain ⟨t₀, ht₀⟩ := exists_sq_modEq_neg_one_of_primes rest hrest_primes hrest_nodup k
      (fun q hq => hjac q (by simp [hq]))
    have : Fact p.Prime := ⟨hp_prime⟩
    have hjp : jacobiSym k p = 1 := hjac p (by simp)
    have hne0 : (k : ZMod p) ≠ 0 := by
      intro h0
      have hj0 : jacobiSym k p = 0 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        have : legendreSym p k = 0 := by simp [legendreSym, h0]
        exact this
      omega
    have hsq : IsSquare (k : ZMod p) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym] at hjp
      exact (legendreSym.eq_one_iff p hne0).mp hjp
    obtain ⟨r, hr⟩ := hsq
    let r_nat : ℕ := r.val
    have hcop : rest.prod.Coprime p := by
      rw [Nat.coprime_list_prod_left_iff]
      intro q hq
      exact (Nat.coprime_primes (hrest_primes q hq).1 hp_prime).mpr
        (fun heq => hp_not_mem (heq ▸ hq))
    let t₀_nat : ℕ := (t₀ % (rest.prod : ℤ)).toNat
    let crt := Nat.chineseRemainder hcop t₀_nat r_nat
    refine ⟨(crt.val : ℤ), ?_⟩
    rw [List.prod_cons, Nat.cast_mul]
    have hcop_z : IsCoprime (p : ℤ) (rest.prod : ℤ) := by
      have := Nat.isCoprime_iff_coprime.mpr hcop.symm
      exact this
    refine hcop_z.mul_dvd ?_ ?_
    · have hmod_p : (crt.val : ZMod p) = r := by
        have h : crt.val ≡ r_nat [MOD p] := crt.property.2
        have hz : (crt.val : ZMod p) = (r_nat : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
        simpa [r_nat, ZMod.natCast_zmod_val] using hz
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((crt.val : ℤ) ^ 2 - k) p).mp ?_
      push_cast
      rw [hmod_p, sq, ← hr, sub_self]
    · have hrest_pos : 0 < rest.prod := List.prod_pos (fun q hq => (hrest_primes q hq).1.pos)
      have hmod_r : (crt.val : ℤ) ≡ t₀ [ZMOD (rest.prod : ℤ)] := by
        have h1 : (crt.val : ℤ) ≡ (t₀_nat : ℤ) [ZMOD (rest.prod : ℤ)] := by
          exact_mod_cast crt.property.1
        have h2 : (t₀_nat : ℤ) = t₀ % (rest.prod : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg t₀ (by positivity))
        rw [h2] at h1
        exact h1.trans (Int.mod_modEq t₀ (rest.prod : ℤ))
      have hdvd_diff : (rest.prod : ℤ) ∣ ((crt.val : ℤ) ^ 2 - t₀ ^ 2) := by
        have hsub : t₀ ^ 2 ≡ (crt.val : ℤ) ^ 2 [ZMOD (rest.prod : ℤ)] := (hmod_r.pow 2).symm
        exact Int.modEq_iff_dvd.mp hsub
      have hEq : (crt.val : ℤ) ^ 2 - k = ((crt.val : ℤ) ^ 2 - t₀ ^ 2) + (t₀ ^ 2 - k) := by ring
      rw [hEq]
      exact dvd_add hdvd_diff ht₀

theorem sum_three_squares_of_mod_eight_eq_three_squarefree
    (m : ℕ) (hsq : Squarefree m) (hm8 : m % 8 = 3) :
    ∃ x y z : ℤ, (m : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  by_cases hm3 : m = 3
  · subst hm3; exact ⟨1, 1, 1, by norm_num⟩
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  let ps : List ℕ := m.primeFactors.toList
  have hps_nodup : ps.Nodup := m.primeFactors.nodup_toList
  have hps_primes : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1 := by
    intro p hp
    have hpm : p ∈ m.primeFactors := Finset.mem_toList.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    refine ⟨hpr, ?_⟩
    rcases hpr.eq_two_or_odd with rfl | hodd
    · have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd; omega
    · exact hodd
  have hps_prod : ps.prod = m := by
    change m.primeFactors.toList.prod = m
    rw [Finset.prod_toList]
    exact Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨a, ha8, ha_cop, ha_jac⟩ := exists_nat_modEq_jacobi_neg_two ps hps_primes hps_nodup
  rw [hps_prod] at ha_cop
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (8 * m) (by omega) ha_cop
  have hq8 : q % 8 = 1 := by
    have h : q % 8 = a % 8 := hq_mod.of_dvd (show 8 ∣ 8 * m from ⟨m, rfl⟩)
    omega
  have hq4 : q % 4 = 1 := by omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hcop_qm : q.Coprime m :=
    ((modEq_coprime_left hq_mod).mpr ha_cop).symm.coprime_mul_left.symm
  have hcop_2qm : (2 * q).Coprime m := by
    refine Nat.Coprime.mul_left ?_ hcop_qm
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega))
  have hj_neg_m_q : jacobiSym (-(m : ℤ)) q = 1 := by
    have hchi : ZMod.χ₄ q = 1 := by rw [ZMod.χ₄_nat_mod_four, hq4]; rfl
    rw [show (-(m : ℤ)) = (-1 : ℤ) * (m : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd, hchi, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq4]
    have hprod_jac : ∀ (a' : ℤ) (s' : Finset ℕ), (∀ p ∈ s', p ≠ 0) →
        jacobiSym a' (∏ p ∈ s', p) = ∏ p ∈ s', jacobiSym a' p := by
      intro a' s' hs'
      induction s' using Finset.cons_induction with
      | empty => simp [jacobiSym.one_right]
      | cons p s hp ih =>
        have hp0 : p ≠ 0 := hs' p (Finset.mem_cons_self p s)
        have hs0 : ∀ q ∈ s, q ≠ 0 := fun q hq => hs' q (Finset.mem_cons_of_mem hq)
        have hps0 : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
        rw [Finset.prod_cons, Finset.prod_cons]
        have : NeZero p := ⟨hp0⟩
        have : NeZero (∏ q ∈ s, q) := ⟨hps0⟩
        rw [jacobiSym.mul_right, ih hs0]
    have hm_pf_ne0 : ∀ p ∈ m.primeFactors, p ≠ 0 :=
      fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hprod_eq : jacobiSym (q : ℤ) m = ∏ p ∈ m.primeFactors, jacobiSym (q : ℤ) p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact hprod_jac (q : ℤ) m.primeFactors hm_pf_ne0
    have hprod_neg2 : jacobiSym (-2 : ℤ) m = ∏ p ∈ m.primeFactors, jacobiSym (-2 : ℤ) p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact hprod_jac (-2 : ℤ) m.primeFactors hm_pf_ne0
    rw [hprod_eq, Finset.prod_congr rfl (fun p hp => by
      have hp_mem : p ∈ ps := Finset.mem_toList.mpr hp
      have hp_dvd : p ∣ 8 * m := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 8
      have hmod_p : (q : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast (hq_mod.of_dvd hp_dvd)
      rw [jacobiSym.mod_left' hmod_p, ha_jac p hp_mem]), ← hprod_neg2,
      jacobiSym.at_neg_two hm_odd]
    have hm_zmod8 : (m : ZMod 8) = 3 := by
      rw [← ZMod.natCast_mod m 8, hm8]; rfl
    change (match (m : ZMod 8) with
      | 0 => 0 | 2 => 0 | 4 => 0 | 6 => 0
      | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1) = 1
    rw [hm_zmod8]
  have : Fact q.Prime := ⟨hq_prime⟩
  have hneg_m_ne0 : (-(m : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ (m : ℤ) :=
      dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-(m : ℤ)) q).mp (by simpa using h0))
    have : q ∣ m := by exact_mod_cast hdvd
    have := Nat.le_of_dvd (by omega) this
    omega
  have hsq_neg_m : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hj_neg_m_q
    have hne0' : (((-(m : ℤ) : ℤ)) : ZMod q) ≠ 0 := by simpa using hneg_m_ne0
    exact (legendreSym.eq_one_iff q hne0').mp hj_neg_m_q
  obtain ⟨b₀, hb₀⟩ := hsq_neg_m
  let b : ℤ := if b₀.val % 2 = 1 then (b₀.val : ℤ) else (b₀.val : ℤ) + (q : ℤ)
  have hb_odd : Odd b := by
    by_cases h : b₀.val % 2 = 1
    · exact ⟨(b₀.val / 2 : ℕ), by simp only [b, h, ↓reduceIte]; omega⟩
    · exact ⟨((b₀.val + q) / 2 : ℕ), by simp only [b, h, ↓reduceIte]; omega⟩
  have h2q_dvd : (2 * (q : ℤ)) ∣ (b ^ 2 + (m : ℤ)) := by
    have hcop_2q : IsCoprime (2 : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; have : q % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega))
    refine hcop_2q.mul_dvd ?_ ?_
    · obtain ⟨j, hj⟩ := hb_odd
      have hm2 : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + 1 := by omega
      refine ⟨2 * j ^ 2 + 2 * j + ((m / 2 : ℕ) : ℤ) + 1, ?_⟩
      rw [hj, hm2]; ring
    · refine (ZMod.intCast_zmod_eq_zero_iff_dvd (b ^ 2 + (m : ℤ)) q).mp ?_
      have hb_z : (b : ZMod q) = b₀ := by
        by_cases h : b₀.val % 2 = 1 <;> simp [b, h]
      push_cast
      rw [hb_z, sq, ← hb₀]
      simp
  obtain ⟨inv2q, hinv2q⟩ : ∃ inv2q : ℤ, (m : ℤ) ∣ ((2 * (q : ℤ)) * inv2q - 1) := by
    have hcop_z : IsCoprime (2 * (q : ℤ)) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_2qm
    obtain ⟨u, v, huv⟩ := hcop_z
    exact ⟨u, ⟨-v, by linarith⟩⟩
  have hinv_jac : ∀ p ∈ ps, jacobiSym (-inv2q) p = 1 := by
    intro p hp
    have hpm : p ∈ m.primeFactors := Finset.mem_toList.mp hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    have hp_prime : p.Prime := (hps_primes p hp).1
    have hp_odd' : p ≠ 2 := by have := (hps_primes p hp).2; omega
    have : Fact p.Prime := ⟨hp_prime⟩
    have hj_2q_p : jacobiSym (2 * (q : ℤ)) p = jacobiSym (-1 : ℤ) p := by
      have hp_dvd_8m : p ∣ 8 * m := dvd_mul_of_dvd_right hp_dvd 8
      have hmod_p : (q : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast (hq_mod.of_dvd hp_dvd_8m)
      have h1 : jacobiSym (-2 * (q : ℤ)) p = 1 := by
        have hrew : (-2 * (q : ℤ)) = (-2 : ℤ) * (q : ℤ) := by ring
        rw [hrew, jacobiSym.mul_left, jacobiSym.mod_left' hmod_p, ha_jac p hp]
        have hneg2_ne : ((-2 : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd2 : p ∣ 2 := by
            have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
            exact Int.ofNat_dvd.mp (by simpa using hd.neg_right)
          have := Nat.le_of_dvd (by norm_num) hdvd2
          have := hp_prime.two_le; omega
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        rcases legendreSym.eq_one_or_neg_one p hneg2_ne with h | h <;> simp [h]
      have hmul : jacobiSym (-1 : ℤ) p * jacobiSym (2 * (q : ℤ)) p = jacobiSym (-2 * (q : ℤ)) p := by
        rw [← jacobiSym.mul_left]; congr 1; ring
      have hsq1 : jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p = 1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.at_neg_one hp_odd']
        rcases chi4_one_or_neg_one (hps_primes p hp).2 with h | h <;> simp [h]
      calc jacobiSym (2 * (q : ℤ)) p
          = jacobiSym (-1 : ℤ) p * (jacobiSym (-1 : ℤ) p * jacobiSym (2 * (q : ℤ)) p) := by
            rw [← mul_assoc, hsq1, one_mul]
        _ = jacobiSym (-1 : ℤ) p * 1 := by rw [hmul, h1]
        _ = jacobiSym (-1 : ℤ) p := mul_one _
    have hdvd_p : (p : ℤ) ∣ ((2 * (q : ℤ)) * inv2q - 1) :=
      dvd_trans (by exact_mod_cast hp_dvd) hinv2q
    have hmod_1 : (2 * (q : ℤ)) * (-inv2q) ≡ -1 [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      rcases hdvd_p with ⟨w, hw⟩
      exact ⟨w, by linarith⟩
    have hprod_j : jacobiSym (2 * (q : ℤ)) p * jacobiSym (-inv2q) p = jacobiSym (-1 : ℤ) p := by
      rw [← jacobiSym.mul_left]; exact jacobiSym.mod_left' hmod_1
    have hsq1 : jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p = 1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.at_neg_one hp_odd']
      rcases chi4_one_or_neg_one (hps_primes p hp).2 with h | h <;> simp [h]
    rw [hj_2q_p] at hprod_j
    calc jacobiSym (-inv2q) p
        = jacobiSym (-1 : ℤ) p * (jacobiSym (-1 : ℤ) p * jacobiSym (-inv2q) p) := by
          rw [← mul_assoc, hsq1, one_mul]
      _ = jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p := by rw [hprod_j]
      _ = 1 := hsq1
  obtain ⟨t, ht_raw⟩ := exists_sq_modEq_neg_one_of_primes ps hps_primes hps_nodup (-inv2q) hinv_jac
  rw [hps_prod] at ht_raw
  have hm_dvd_t : (m : ℤ) ∣ (2 * (q : ℤ) * t ^ 2 + 1) := by
    have h1 : (m : ℤ) ∣ ((2 * (q : ℤ)) * (t ^ 2 - (-inv2q))) := dvd_mul_of_dvd_right ht_raw _
    have hEq : 2 * (q : ℤ) * t ^ 2 + 1 =
        (2 * (q : ℤ)) * (t ^ 2 - (-inv2q)) - ((2 * (q : ℤ)) * inv2q - 1) := by ring
    rw [hEq]
    exact dvd_sub h1 hinv2q
  obtain ⟨k, hk⟩ := hm_dvd_t
  obtain ⟨s, hs⟩ := h2q_dvd
  have h2q_dvd_A22 : (2 * (q : ℤ)) ∣ (b ^ 2 * k + 1) := by
    have hcop_z : IsCoprime (2 * (q : ℤ)) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_2qm
    refine hcop_z.dvd_of_dvd_mul_left ?_
    have hEq : (m : ℤ) * (b ^ 2 * k + 1) = b ^ 2 * ((m : ℤ) * k) + (m : ℤ) := by ring
    have hEq2 : b ^ 2 * (2 * (q : ℤ) * t ^ 2 + 1) + (m : ℤ) =
        2 * (q : ℤ) * (b ^ 2 * t ^ 2) + (b ^ 2 + m) := by ring
    rw [hEq, ← hk, hEq2, hs]
    exact ⟨b ^ 2 * t ^ 2 + s, by ring⟩
  obtain ⟨d, hd⟩ := h2q_dvd_A22
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(m : ℤ), 2 * t * q, t * b;
       2 * t * q, 2 * q * k, b * k;
       t * b, b * k, d]
  have hA_sym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hmk : (m : ℤ) * k = 2 * (q : ℤ) * t ^ 2 + 1 := hk.symm
    have hqd : 2 * (q : ℤ) * d = b ^ 2 * k + 1 := hd.symm
    linear_combination ((m : ℤ) * k - 2 * (q : ℤ) * t ^ 2) * hqd + hmk
  let sq2q : ℝ := Real.sqrt (2 * (q : ℝ))
  let sqm : ℝ := Real.sqrt (m : ℝ)
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
    linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsq2q_sq : sq2q ^ 2 = 2 * (q : ℝ) := Real.sq_sqrt (le_of_lt h2q_pos)
  have hsqm_sq : sqm ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos_r)
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    !![sqm, 2 * (t : ℝ) * (q : ℝ) / sqm, (t : ℝ) * (b : ℝ) / sqm;
       0, sq2q / sqm, (b : ℝ) / (sq2q * sqm);
       0, 0, 1 / sq2q]
  have hsq2q_pos : 0 < sq2q := Real.sqrt_pos.mpr h2q_pos
  have hsqm_pos : 0 < sqm := Real.sqrt_pos.mpr hm_pos_r
  have hL_det : |L.det| = 1 := by
    have hdet_eq : L.det = sqm * (sq2q / sqm) * (1 / sq2q) := by
      rw [Matrix.det_fin_three]; simp [L]
    rw [hdet_eq]
    have hval : sqm * (sq2q / sqm) * (1 / sq2q) = 1 := by
      field_simp [ne_of_gt hsqm_pos, ne_of_gt hsq2q_pos]
    rw [hval, abs_one]
  have hgram : ∀ v : Fin 3 → ℤ,
      ((v ⬝ᵥ A.mulVec v : ℤ) : ℝ) = ∑ i : Fin 3, (L.mulVec (fun j => (v j : ℝ)) i) ^ 2 := by
    intro v
    have hkr : (m : ℝ) * (k : ℝ) = 2 * (q : ℝ) * (t : ℝ) ^ 2 + 1 := by
      have : ((m : ℤ) * k : ℤ) = 2 * (q : ℤ) * t ^ 2 + 1 := hk.symm
      exact_mod_cast this
    have hdr : 2 * (q : ℝ) * (d : ℝ) = (b : ℝ) ^ 2 * (k : ℝ) + 1 := by
      have : 2 * (q : ℤ) * d = b ^ 2 * k + 1 := hd.symm
      exact_mod_cast this
    simp only [A, L, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    field_simp [ne_of_gt hsqm_pos, ne_of_gt hsq2q_pos]
    rw [hsqm_sq, hsq2q_sq]
    have hkr' : (m : ℝ) * (k : ℝ) - 2 * (q : ℝ) * (t : ℝ) ^ 2 - 1 = 0 := by linarith
    have hdr' : 2 * (q : ℝ) * (d : ℝ) - (b : ℝ) ^ 2 * (k : ℝ) - 1 = 0 := by linarith
    have hsq2q_4 : sq2q ^ 4 = (2 * (q : ℝ)) ^ 2 := by
      rw [show sq2q ^ 4 = (sq2q ^ 2) ^ 2 by ring, hsq2q_sq]
    ring_nf
    rw [hsq2q_4, hsq2q_sq]
    linear_combination
      (m : ℝ) * (v 2 : ℝ) ^ 2 * hdr' +
      (2 * (q : ℝ) * (v 1 : ℝ) + (b : ℝ) * (v 2 : ℝ)) ^ 2 * hkr'
  obtain ⟨x, y, z, hxyz⟩ := unimodular_three_represents_sq A L hA_sym hA_det hL_det hgram ![1, 0, 0]
  have h00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ A.mulVec ![1, 0, 0] = (m : ℤ) := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨x, y, z, by rwa [h00] at hxyz⟩

/-! ### Part 5: General `N ≡ 3 (mod 8)` and Gauss's Eureka Theorem -/

theorem sum_three_squares_of_mod_eight_eq_three (N : ℕ) (hN : N % 8 = 3) :
    ∃ x y z : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hsq : Squarefree N
    · exact sum_three_squares_of_mod_eight_eq_three_squarefree N hsq hN
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp_prime, hpp_dvd⟩ := hsq
      have hp_odd : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · have : 4 ∣ N := hpp_dvd; omega
        · exact hodd
      have hpp_mod8 : (p * p) % 8 = 1 := by
        have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.mul_mod, h]
      obtain ⟨M, hM⟩ := hpp_dvd
      have hM_mod8 : M % 8 = 3 := by
        have := congr_arg (· % 8) hM
        rw [Nat.mul_mod, hpp_mod8, one_mul, Nat.mod_mod] at this
        omega
      have hM_lt : M < N := by
        have hp2 : 1 < p * p := by nlinarith [hp_prime.two_le]
        have hM_pos : 0 < M := by omega
        nlinarith
      obtain ⟨x, y, z, hxyz⟩ := ih M hM_lt hM_mod8
      refine ⟨p * x, p * y, p * z, ?_⟩
      have hcast : (N : ℤ) = (p : ℤ) ^ 2 * (M : ℤ) := by
        have : (N : ℤ) = ((p * p * M : ℕ) : ℤ) := by exact_mod_cast hM
        push_cast at this; linarith
      rw [hcast, hxyz]; ring

/-- **Gauss's Eureka Theorem**: Every natural number `Q` is a sum of three triangular numbers
`a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2`. -/
theorem gauss_eureka (Q : ℕ) :
    ∃ a b c : ℕ, Q = a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2 := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_squares_of_mod_eight_eq_three (8 * Q + 3) (by omega)
  let u := x.natAbs
  let v := y.natAbs
  let w := z.natAbs
  have huvw : 8 * Q + 3 = u ^ 2 + v ^ 2 + w ^ 2 := by
    have : ((8 * Q + 3 : ℕ) : ℤ) = ((u ^ 2 + v ^ 2 + w ^ 2 : ℕ) : ℤ) := by
      push_cast [u, v, w]; simpa [sq_abs] using hxyz
    exact_mod_cast this
  have hsq_mod8 : ∀ k : ℕ, k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
    intro k
    have : k % 8 < 8 := Nat.mod_lt k (by omega)
    rw [sq, Nat.mul_mod]
    interval_cases (k % 8) <;> decide
  have hu_odd : u % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hu1 : u ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : u % 8 = 0 ∨ u % 8 = 2 ∨ u % 8 = 4 ∨ u % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hu1; omega)
  have hv_odd : v % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hv1 : v ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : v % 8 = 0 ∨ v % 8 = 2 ∨ v % 8 = 4 ∨ v % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hv1; omega)
  have hw_odd : w % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hw1 : w ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : w % 8 = 0 ∨ w % 8 = 2 ∨ w % 8 = 4 ∨ w % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hw1; omega)
  let a := u / 2 + 1
  let b := v / 2 + 1
  let c := w / 2 + 1
  have htri_sq : ∀ k : ℕ, k % 2 = 1 → 8 * ((k / 2 + 1) * (k / 2) / 2) + 1 = k ^ 2 := by
    intro k hk
    have hdiv : (k / 2 + 1) * (k / 2) = 2 * ((k / 2 + 1) * (k / 2) / 2) := by
      have hev : 2 ∣ (k / 2 + 1) * (k / 2) := Nat.even_mul_pred_self (k / 2 + 1) |> even_iff_two_dvd.mp
      exact (Nat.mul_div_cancel' hev).symm
    have hkl : k = 2 * (k / 2) + 1 := by omega
    nlinarith
  have ha := htri_sq u hu_odd
  have hb := htri_sq v hv_odd
  have hc := htri_sq w hw_odd
  refine ⟨a, b, c, ?_⟩
  simp only [a, b, c, Nat.add_sub_cancel]
  omega

/-! ### Part 6: Even-sphere class 2M (M odd, i.e., N ≡ 2, 6 (mod 8)) -/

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
  obtain ⟨s, t, u, hstu⟩ := unimodular_three_represents_sq A L hA_sym hA_det hL_det hgram ![1, 0, 0]
  have h00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ A.mulVec ![1, 0, 0] = 2 * (M : ℤ) := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨s, t, u, by rwa [h00] at hstu⟩

/-! ### Part 7: Congruence classes N ≡ 1, 5 (mod 8) and full Legendre theorem -/

private lemma modEq_coprime_left_leg {a b m : ℕ} (h : a ≡ b [MOD m]) :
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
    refine (modEq_coprime_left_leg ha0_N).mpr ?_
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
    unimodular_three_represents_sq A L hA_sym hA_det hL_det hgram ![1, 0, 0]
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
        · obtain ⟨s, t, u, hstu⟩ := sum_three_squares_of_two_mul_odd (N / 2) (by omega)
          have hN_eq : (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) := by omega
          exact ⟨s, t, u, by linarith⟩
        · exact sum_three_squares_of_mod_eight_eq_three N h3
        · exact sum_three_squares_of_mod_eight_eq_one_or_five N (Or.inr h5)
        · obtain ⟨s, t, u, hstu⟩ := sum_three_squares_of_two_mul_odd (N / 2) (by omega)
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

end SumThreeSquares

/-!
# Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`)

Standalone, self-contained Mathlib4 PR candidate combining Legendre's three-square
theorem (`SumThreeSquares`), Gauss's Eureka theorem (`SumThreeSquares.gauss_eureka`),
and a pure-integer Nathanson (1987) proof of the full Fermat–Cauchy Polygonal Number
Theorem (`PolygonalNumber.cauchy_polygonal_number_theorem`) for every `k ≥ 3` and `n : ℕ`.
Zero `sorry`, zero `native_decide`, default `maxHeartbeats`, standard Lean axioms only.

## Author

Jeff Yong Kah Fai (杨家辉) (yongkahfai) — Apache-2.0
-/

namespace PolygonalNumber

/-- The `x`-th `k`-gonal number: `p_k(x) = (k - 2) * x * (x - 1) / 2 + x`. -/
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

@[simp] lemma polygonalNumber_zero (k : ℕ) : polygonalNumber k 0 = 0 := by
  simp [polygonalNumber]

@[simp] lemma polygonalNumber_one (k : ℕ) : polygonalNumber k 1 = 1 := by
  simp [polygonalNumber]

/-- The `x`-th triangular number: `tri x = x * (x - 1) / 2`. -/
def tri (x : ℕ) : ℕ := x * (x - 1) / 2

lemma polygonalNumber_eq_tri (k x : ℕ) :
    polygonalNumber k x = (k - 2) * tri x + x := rfl

lemma two_mul_tri (x : ℕ) : 2 * tri x = x * (x - 1) := by
  unfold tri
  have hdvd : 2 ∣ x * (x - 1) := by
    cases x with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
  exact Nat.mul_div_cancel' hdvd

/-! ### Part 1: Exact 0-indexed base cases (`k = 3` and `k = 4`) -/

/-- Exact 0-indexed shift: `polygonalNumber 3 x = tri (x + 1)`. -/
lemma polygonalNumber_three_eq_tri_succ (x : ℕ) :
    polygonalNumber 3 x = tri (x + 1) := by
  have h1 := two_mul_tri (x + 1)
  have h2 := two_mul_tri x
  have hp : polygonalNumber 3 x = tri x + x := by
    simp [polygonalNumber_eq_tri]
  rw [hp]
  cases x with
  | zero => simp [tri]
  | succ k =>
    simp only [Nat.add_sub_cancel] at h1 h2
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    have heq : 2 * tri (k + 1 + 1) = 2 * (tri (k + 1) + (k + 1)) := by
      calc 2 * tri (k + 1 + 1) = (k + 2) * (k + 1) := h1
        _ = (k + 1) * k + 2 * (k + 1) := hmul
        _ = 2 * tri (k + 1) + 2 * (k + 1) := by rw [← h2]
        _ = 2 * (tri (k + 1) + (k + 1)) := by ring
    exact (Nat.mul_left_cancel (by omega : 0 < 2) heq).symm

/-- `tri a = polygonalNumber 3 (a - 1)` for every `a : ℕ` (since `tri 0 = 0 = tri 1`). -/
lemma tri_eq_polygonalNumber_three_pred (a : ℕ) :
    tri a = polygonalNumber 3 (a - 1) := by
  cases a with
  | zero => simp [tri]
  | succ k =>
    simpa [Nat.add_sub_cancel] using (polygonalNumber_three_eq_tri_succ k).symm

/-- Exact identity: `polygonalNumber 4 x = x ^ 2`. -/
lemma polygonalNumber_four_eq_sq (x : ℕ) :
    polygonalNumber 4 x = x ^ 2 := by
  have h := two_mul_tri x
  have hp : polygonalNumber 4 x = 2 * tri x + x := by
    simp [polygonalNumber_eq_tri]
  rw [hp, h]
  cases x with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- **Cauchy's Theorem at `k = 3`**: every natural number is a sum of 3 triangular numbers. -/
theorem cauchy_triangular (n : ℕ) :
    ∃ x : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber 3 (x i) := by
  obtain ⟨a, b, c, h⟩ := SumThreeSquares.gauss_eureka n
  refine ⟨![a - 1, b - 1, c - 1], ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← tri_eq_polygonalNumber_three_pred a,
      ← tri_eq_polygonalNumber_three_pred b,
      ← tri_eq_polygonalNumber_three_pred c]
  exact h

/-- **Cauchy's Theorem at `k = 4`**: every natural number is a sum of 4 squares. -/
theorem cauchy_square (n : ℕ) :
    ∃ x : Fin 4 → ℕ, n = ∑ i : Fin 4, polygonalNumber 4 (x i) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, c, d], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    polygonalNumber_four_eq_sq]
  linarith

/-! ### Part 2: Pure-integer Nathanson (1987) lemma -/

private lemma odd_sq_mod8 (t : ℤ) (ht : t % 2 = 1) : t ^ 2 % 8 = 1 := by
  have h8 : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)

private lemma nat_odd_sq_mod8 (B : ℕ) (hB : B % 2 = 1) : B ^ 2 % 8 = 1 := by
  have h8 : B % 8 = 1 ∨ B % 8 = 3 ∨ B % 8 = 5 ∨ B % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> (rw [sq, Nat.mul_mod, h])

private lemma four_dvd_aligned (B t1 t2 t3 : ℤ)
    (hB : B % 2 = 1) (h1 : t1 % 2 = 1) (h2 : t2 % 2 = 1) (h3 : t3 % 2 = 1) :
    ∃ s1 s2 s3 : ℤ,
      s1 ^ 2 = t1 ^ 2 ∧ s2 ^ 2 = t2 ^ 2 ∧ s3 ^ 2 = t3 ^ 2 ∧
      (4 : ℤ) ∣ (B + s1 + s2 + s3) ∧
      (4 : ℤ) ∣ (B + s1 - s2 - s3) ∧
      (4 : ℤ) ∣ (B - s1 + s2 - s3) ∧
      (4 : ℤ) ∣ (B - s1 - s2 + s3) := by
  -- Flip signs of s1, s2, s3 so B + s1 + s2 + s3 ≡ 0 (mod 4)
  let s2 : ℤ := t2
  let s3 : ℤ := t3
  let s1 : ℤ := if (B + t1 + t2 + t3) % 4 = 0 then t1 else -t1
  have hs1_sq : s1 ^ 2 = t1 ^ 2 := by dsimp only [s1]; split_ifs <;> ring
  have hs1_odd : s1 % 2 = 1 := by dsimp only [s1]; split_ifs <;> omega
  have hsum : (B + s1 + s2 + s3) % 4 = 0 := by
    dsimp only [s1, s2, s3]
    split_ifs with h
    · exact h
    · have : (B + t1 + t2 + t3) % 4 = 2 := by omega
      omega
  refine ⟨s1, s2, s3, hs1_sq, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Nathanson's (1987) Cauchy Lemma**: for odd `B ≥ 1` and `a : ℕ` with
`B² < 8a + 4B` and `6a < B² - B + 4`, there exist `x1, x2, x3, x4 : ℕ` with
`tri x1 + tri x2 + tri x3 + tri x4 = a` and `x1 + x2 + x3 + x4 = B`. -/
theorem nathanson_cauchy_lemma (a B : ℕ) (hB_odd : B % 2 = 1)
    (hlo : B ^ 2 < 8 * a + 4 * B) (hhi : 6 * a < B ^ 2 - B + 4) :
    ∃ x1 x2 x3 x4 : ℕ,
      tri x1 + tri x2 + tri x3 + tri x4 = a ∧ x1 + x2 + x3 + x4 = B := by
  have hB2_mod8 : B ^ 2 % 8 = 1 := nat_odd_sq_mod8 B hB_odd
  let M : ℕ := 8 * a + 4 * B - B ^ 2
  have hle_B2 : B ^ 2 ≤ 8 * a + 4 * B := Nat.le_of_lt hlo
  have hMz : (M : ℤ) = 8 * (a : ℤ) + 4 * (B : ℤ) - (B : ℤ) ^ 2 := by
    dsimp only [M]; zify [hle_B2]
  have hM_mod8 : M % 8 = 3 := by
    have hBz : (B : ℤ) % 2 = 1 := by exact_mod_cast hB_odd
    have hB2z : (B : ℤ) ^ 2 % 8 = 1 := by exact_mod_cast hB2_mod8
    have hM8z : (M : ℤ) % 8 = 3 := by omega
    exact_mod_cast hM8z
  obtain ⟨t1, t2, t3, hM_eq⟩ := SumThreeSquares.sum_three_squares_of_mod_eight_eq_three M hM_mod8
  have hsum_sq : t1 ^ 2 + t2 ^ 2 + t3 ^ 2 = 8 * (a : ℤ) + 4 * (B : ℤ) - (B : ℤ) ^ 2 := by
    linarith
  -- Since t1² + t2² + t3² ≡ 3 (mod 8), all three t_i must be odd
  have hsq_mod4 : ∀ t : ℤ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := fun t => by
    have h := (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega)
    rcases h with h | h | h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)
  have ht1_odd : t1 % 2 = 1 := by
    have h1 := hsq_mod4 t1; have h2 := hsq_mod4 t2; have h3 := hsq_mod4 t3
    have ht1_sq : t1 ^ 2 % 4 = 1 := by omega
    by_contra hne
    have : t1 % 4 = 0 ∨ t1 % 4 = 2 := by omega
    rcases this with h | h <;> (rw [sq, Int.mul_emod, h] at ht1_sq; norm_num at ht1_sq)
  have ht2_odd : t2 % 2 = 1 := by
    have h1 := hsq_mod4 t1; have h2 := hsq_mod4 t2; have h3 := hsq_mod4 t3
    have ht2_sq : t2 ^ 2 % 4 = 1 := by omega
    by_contra hne
    have : t2 % 4 = 0 ∨ t2 % 4 = 2 := by omega
    rcases this with h | h <;> (rw [sq, Int.mul_emod, h] at ht2_sq; norm_num at ht2_sq)
  have ht3_odd : t3 % 2 = 1 := by
    have h1 := hsq_mod4 t1; have h2 := hsq_mod4 t2; have h3 := hsq_mod4 t3
    have ht3_sq : t3 ^ 2 % 4 = 1 := by omega
    by_contra hne
    have : t3 % 4 = 0 ∨ t3 % 4 = 2 := by omega
    rcases this with h | h <;> (rw [sq, Int.mul_emod, h] at ht3_sq; norm_num at ht3_sq)
  obtain ⟨s1, s2, s3, hs1, hs2, hs3, hd1, hd2, hd3, hd4⟩ :=
    four_dvd_aligned (B : ℤ) t1 t2 t3 (by omega) ht1_odd ht2_odd ht3_odd
  obtain ⟨y1, hy1⟩ := hd1
  obtain ⟨y2, hy2⟩ := hd2
  obtain ⟨y3, hy3⟩ := hd3
  obtain ⟨y4, hy4⟩ := hd4
  -- Cauchy–Schwarz: (|s1| + |s2| + |s3|)² ≤ 3(s1² + s2² + s3²) < (B + 4)²
  have hcs : (|s1| + |s2| + |s3|) ^ 2 ≤ 3 * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) := by
    nlinarith [sq_nonneg (|s1| - |s2|), sq_nonneg (|s2| - |s3|), sq_nonneg (|s3| - |s1|),
      sq_abs s1, sq_abs s2, sq_abs s3]
  have hhi_z : 6 * (a : ℤ) < (B : ℤ) ^ 2 - (B : ℤ) + 4 := by
    have hB_le : B ≤ B ^ 2 := by
      rw [sq]; exact Nat.le_mul_self B
    have hc : ((6 * a : ℕ) : ℤ) < ((B ^ 2 - B + 4 : ℕ) : ℤ) := by exact_mod_cast hhi
    push_cast [Nat.cast_sub hB_le] at hc
    exact hc
  have hlt_sq : (|s1| + |s2| + |s3|) ^ 2 < ((B : ℤ) + 4) ^ 2 := by
    have hs_eq : s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = t1 ^ 2 + t2 ^ 2 + t3 ^ 2 := by rw [hs1, hs2, hs3]
    linarith
  have habs_lt : |s1| + |s2| + |s3| < (B : ℤ) + 4 := by
    have hnn1 : 0 ≤ |s1| + |s2| + |s3| := by positivity
    have hnn2 : 0 ≤ (B : ℤ) + 4 := by omega
    nlinarith only [hlt_sq, hnn1, hnn2]
  have habs1 := abs_le.mp (le_refl |s1|)
  have habs2 := abs_le.mp (le_refl |s2|)
  have habs3 := abs_le.mp (le_refl |s3|)
  -- Since 4 * y_i > -4, we have y_i ≥ 0!
  have hy1_nn : 0 ≤ y1 := by linarith
  have hy2_nn : 0 ≤ y2 := by linarith
  have hy3_nn : 0 ≤ y3 := by linarith
  have hy4_nn : 0 ≤ y4 := by linarith
  let x1 := y1.toNat
  let x2 := y2.toNat
  let x3 := y3.toNat
  let x4 := y4.toNat
  have hx1 : (x1 : ℤ) = y1 := Int.toNat_of_nonneg hy1_nn
  have hx2 : (x2 : ℤ) = y2 := Int.toNat_of_nonneg hy2_nn
  have hx3 : (x3 : ℤ) = y3 := Int.toNat_of_nonneg hy3_nn
  have hx4 : (x4 : ℤ) = y4 := Int.toNat_of_nonneg hy4_nn
  have hsum_x_z : (x1 : ℤ) + (x2 : ℤ) + (x3 : ℤ) + (x4 : ℤ) = (B : ℤ) := by linarith
  have hsum_sq_x_z :
      (x1 : ℤ) ^ 2 + (x2 : ℤ) ^ 2 + (x3 : ℤ) ^ 2 + (x4 : ℤ) ^ 2 = 2 * (a : ℤ) + (B : ℤ) := by
    have h16 : (4 * y1) ^ 2 + (4 * y2) ^ 2 + (4 * y3) ^ 2 + (4 * y4) ^ 2 =
        4 * ((B : ℤ) ^ 2 + (s1 ^ 2 + s2 ^ 2 + s3 ^ 2)) := by
      rw [← hy1, ← hy2, ← hy3, ← hy4]; ring
    have hs_eq : s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = t1 ^ 2 + t2 ^ 2 + t3 ^ 2 := by rw [hs1, hs2, hs3]
    rw [hx1, hx2, hx3, hx4]; linarith
  have htri_z : (tri x1 : ℤ) + (tri x2 : ℤ) + (tri x3 : ℤ) + (tri x4 : ℤ) = (a : ℤ) := by
    have ht : ∀ x : ℕ, 2 * (tri x : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) := fun x => by
      have hn := two_mul_tri x
      cases x with
      | zero => simp [tri]
      | succ k =>
        have hc : ((2 * tri (k + 1) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by exact_mod_cast hn
        push_cast at hc ⊢; linarith
    linarith [ht x1, ht x2, ht x3, ht x4]
  refine ⟨x1, x2, x3, x4, ?_, ?_⟩ <;> omega

/-! ### Part 3: Pure-integer large-`n` theorem (`n ≥ 141 * m`, `m = k - 2 ≥ 3`) -/

/-- For all `m ≥ 3` and `n ≥ 141 * m`, `n` is a sum of 4 `(m + 2)`-gonal numbers plus `r ≤ m - 2`. -/
theorem cauchy_strong_large (m n : ℕ) (hm : 3 ≤ m) (hn : 141 * m ≤ n) :
    ∃ x1 x2 x3 x4 r : ℕ, r ≤ m - 2 ∧
      n = polygonalNumber (m + 2) x1 + polygonalNumber (m + 2) x2 +
          polygonalNumber (m + 2) x3 + polygonalNumber (m + 2) x4 + r := by
  let q : ℕ := n / m
  have hq_ge : 141 ≤ q := by
    have := Nat.div_le_div_right hn (c := m)
    simpa [Nat.mul_div_cancel _ (show 0 < m by omega)] using this
  let s : ℕ := Nat.sqrt (6 * q)
  have hs_lo : s * s ≤ 6 * q := Nat.sqrt_le (6 * q)
  have hs_hi : 6 * q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (6 * q)
  have hs_ge : 29 ≤ s := by
    by_contra hlt; push Not at hlt
    have : (s + 1) * (s + 1) ≤ 29 * 29 := Nat.mul_le_mul (by omega) (by omega)
    omega
  let B1 : ℕ := if (s + 2) % 2 = 1 then s + 2 else s + 3
  -- Pick B ∈ {B1, B1 + 2} avoiding remainder m - 1 modulo m
  let B : ℕ := if (n - B1) % m = m - 1 then B1 + 2 else B1
  have hB_odd : B % 2 = 1 := by dsimp only [B, B1]; split_ifs <;> omega
  have hB_lo : s + 2 ≤ B := by dsimp only [B, B1]; split_ifs <;> omega
  have hB_hi : B ≤ s + 5 := by dsimp only [B, B1]; split_ifs <;> omega
  have hB_le_n : B ≤ n := by
    have hq_mul : m * q ≤ n := Nat.mul_div_le n m
    have hB_le_q : B ≤ 3 * q := by nlinarith only [hs_lo, hs_ge, hB_hi]
    nlinarith only [hm, hq_mul, hB_le_q]
  let r : ℕ := (n - B) % m
  have hr_le : r ≤ m - 2 := by
    have hr_lt : r < m := Nat.mod_lt _ (by omega)
    have hr_ne : r ≠ m - 1 := by
      dsimp only [r, B]
      split_ifs with h
      · intro h2
        have hB12 : B1 + 2 ≤ n := by
          dsimp only [B] at hB_le_n; rw [ite_eq_left h] at hB_le_n; exact hB_le_n
        have hsub : n - B1 = (n - (B1 + 2)) + 2 := by omega
        have hmod : (n - B1) % m = ((n - (B1 + 2)) % m + 2) % m := by
          rw [hsub, Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 2 < m by omega)]
        rw [h, h2] at hmod
        have h1eq : (m - 1 + 2) % m = 1 := by
          have : m - 1 + 2 = m + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (show 1 < m by omega)]
        rw [h1eq] at hmod
        omega
      · exact h
    omega
  let a : ℕ := (n - B) / m
  have hdiv : m * a + r = n - B := Nat.div_add_mod (n - B) m
  have ha_hi : a ≤ q := Nat.div_le_div_right (Nat.sub_le n B)
  have h6a_lt : 6 * a < B ^ 2 - B + 4 := by
    have h1 : (s + 1) * (s + 1) ≤ (B - 1) * (B - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B - 1) * (B - 1) ≤ B ^ 2 - B + 4 := by
      have hsq : (B : ℤ) ^ 2 = ((B : ℤ) - 1) ^ 2 + 2 * ((B : ℤ) - 1) + 1 := by ring
      have hle : B ≤ B ^ 2 := by rw [sq]; exact Nat.le_mul_self B
      zify [hle, show 1 ≤ B by omega]
      nlinarith only [hsq]
    omega
  have hlo : B ^ 2 < 8 * a + 4 * B := by
    have hmq_le_n : m * q ≤ n := Nat.mul_div_le n m
    have h24a_ge : 24 * q ≤ 24 * a + 8 * B + 24 := by
      have hma : (m : ℤ) * (q : ℤ) ≤ (m : ℤ) * (a : ℤ) + (B : ℤ) + (m : ℤ) := by
        have hr_le_m : r ≤ m := by omega
        have hn_eq : (m : ℤ) * (a : ℤ) + (r : ℤ) + (B : ℤ) = (n : ℤ) := by
          have : m * a + r + B = n := by omega
          exact_mod_cast this
        have hmqz : (m : ℤ) * (q : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmq_le_n
        have hrz : (r : ℤ) ≤ (m : ℤ) := by exact_mod_cast hr_le_m
        linarith
      have hm3z : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hBz : (0 : ℤ) ≤ (B : ℤ) := by positivity
      have hmul : (m : ℤ) * (24 * (q : ℤ)) ≤ (m : ℤ) * (24 * (a : ℤ) + 8 * (B : ℤ) + 24) := by
        nlinarith only [hma, hm3z, hBz]
      have hcancel : 24 * (q : ℤ) ≤ 24 * (a : ℤ) + 8 * (B : ℤ) + 24 :=
        le_of_mul_le_mul_left hmul (by linarith)
      exact_mod_cast hcancel
    -- 3*(B² - 4B) = 3B² - 12B ≤ 3s² + 18s + 15 < 4s² - 8s - 64 ≤ 24a
    have hquad : 3 * ((B : ℤ) ^ 2 - 4 * (B : ℤ)) < 4 * ((s : ℤ) ^ 2) - 8 * (B : ℤ) - 24 := by
      have hsz : (29 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_ge
      have hBhiz : (B : ℤ) ≤ (s : ℤ) + 5 := by exact_mod_cast hB_hi
      have hBloz : (s : ℤ) + 2 ≤ (B : ℤ) := by exact_mod_cast hB_lo
      have h1 : 3 * ((B : ℤ) ^ 2 - 4 * (B : ℤ)) ≤ 3 * (((s : ℤ) + 5) ^ 2 - 4 * ((s : ℤ) + 5)) := by
        nlinarith only [hBhiz, hBloz, hsz]
      have h2 : 8 * (B : ℤ) ≤ 8 * ((s : ℤ) + 5) := by linarith
      have h3 : (0 : ℤ) < ((s : ℤ) - 29) ^ 2 + 32 * ((s : ℤ) - 29) + 8 := by nlinarith only [hsz]
      linarith
    have hsloz : (s : ℤ) ^ 2 ≤ 6 * (q : ℤ) := by
      rw [sq]; exact_mod_cast hs_lo
    have h24z : 24 * (q : ℤ) ≤ 24 * (a : ℤ) + 8 * (B : ℤ) + 24 := by exact_mod_cast h24a_ge
    have hfin : (B : ℤ) ^ 2 < 8 * (a : ℤ) + 4 * (B : ℤ) := by linarith
    exact_mod_cast hfin
  obtain ⟨x1, x2, x3, x4, htri, hsum⟩ := nathanson_cauchy_lemma a B hB_odd hlo h6a_lt
  refine ⟨x1, x2, x3, x4, r, hr_le, ?_⟩
  simp only [polygonalNumber_eq_tri, show m + 2 - 2 = m by omega]
  have hcalc :
      (m * tri x1 + x1) + (m * tri x2 + x2) + (m * tri x3 + x3) + (m * tri x4 + x4) + r =
        m * (tri x1 + tri x2 + tri x3 + tri x4) + (x1 + x2 + x3 + x4) + r := by ring
  rw [hcalc, htri, hsum]
  omega

/-! ### Part 4: Universal 291-node small-`n` overlap chain (`n ≤ 145 * m`, all `m ≥ 3`) -/

/-- Minimal 291-node step-`≤ 2` overlap chain `(a, S, x1, x2, x3, x4)` covering `[0, 145 * m]`
for every `m ≥ 3` simultaneously (exported from live Google Colab Phase 6 Probe 1). -/
private def cChunk1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 0, 0, 0, 0), (0, 2, 0, 0, 1, 1), (0, 4, 1, 1, 1, 1), (1, 3, 0, 0, 1, 2),
  (1, 5, 1, 1, 1, 2), (2, 4, 0, 0, 2, 2), (2, 6, 1, 1, 2, 2), (3, 5, 0, 1, 1, 3),
  (3, 7, 1, 2, 2, 2), (4, 6, 0, 1, 2, 3), (4, 8, 2, 2, 2, 2), (5, 7, 0, 2, 2, 3),
  (5, 8, 1, 2, 2, 3), (6, 7, 0, 1, 3, 3), (6, 9, 2, 2, 2, 3), (7, 8, 0, 2, 3, 3),
  (7, 9, 1, 2, 3, 3), (8, 8, 0, 2, 2, 4), (8, 10, 2, 2, 3, 3), (9, 9, 0, 3, 3, 3),
  (9, 10, 1, 3, 3, 3), (10, 9, 0, 2, 3, 4), (10, 11, 2, 3, 3, 3), (11, 9, 1, 1, 2, 5),
  (11, 11, 2, 2, 3, 4), (12, 10, 0, 3, 3, 4), (12, 12, 3, 3, 3, 3), (13, 11, 1, 2, 4, 4),
  (13, 12, 2, 3, 3, 4), (14, 11, 1, 2, 3, 5), (14, 12, 2, 2, 4, 4), (15, 11, 0, 3, 4, 4),
  (15, 13, 3, 3, 3, 4), (16, 12, 1, 3, 3, 5), (16, 13, 2, 3, 4, 4), (17, 12, 1, 2, 4, 5),
  (17, 13, 2, 3, 3, 5), (18, 12, 0, 4, 4, 4), (18, 14, 3, 3, 4, 4), (19, 13, 1, 3, 4, 5),
  (19, 14, 2, 4, 4, 4), (20, 13, 2, 2, 3, 6), (20, 14, 2, 3, 4, 5), (21, 13, 1, 2, 5, 5),
  (21, 15, 3, 4, 4, 4), (22, 14, 1, 4, 4, 5), (22, 15, 3, 3, 4, 5), (23, 14, 1, 3, 5, 5),
  (23, 15, 2, 4, 4, 5)
]

private def cChunk2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (24, 14, 1, 3, 4, 6), (24, 16, 4, 4, 4, 4), (25, 15, 2, 3, 4, 6), (25, 16, 3, 4, 4, 5),
  (26, 15, 1, 4, 5, 5), (26, 16, 3, 3, 5, 5), (27, 15, 1, 4, 4, 6), (27, 16, 2, 4, 5, 5),
  (28, 15, 1, 3, 5, 6), (28, 17, 4, 4, 4, 5), (29, 16, 2, 3, 5, 6), (29, 17, 3, 4, 5, 5),
  (30, 16, 1, 5, 5, 5), (30, 17, 3, 4, 4, 6), (31, 16, 1, 4, 5, 6), (31, 17, 2, 5, 5, 5),
  (32, 16, 2, 2, 6, 6), (32, 18, 4, 4, 5, 5), (33, 17, 3, 3, 4, 7), (33, 18, 3, 5, 5, 5),
  (34, 17, 2, 3, 6, 6), (34, 18, 3, 4, 5, 6), (35, 17, 1, 5, 5, 6), (36, 16, 0, 4, 6, 6),
  (36, 18, 2, 5, 5, 6), (36, 19, 4, 5, 5, 5), (37, 18, 2, 4, 6, 6), (37, 19, 4, 4, 5, 6),
  (38, 18, 2, 4, 5, 7), (38, 19, 3, 5, 5, 6), (39, 17, 1, 3, 6, 7), (39, 19, 3, 4, 6, 6),
  (40, 18, 1, 5, 6, 6), (40, 20, 5, 5, 5, 5), (41, 19, 2, 5, 6, 6), (41, 20, 4, 5, 5, 6),
  (42, 19, 2, 5, 5, 7), (42, 20, 4, 4, 6, 6), (43, 19, 2, 4, 6, 7), (43, 20, 3, 5, 6, 6),
  (44, 19, 3, 3, 5, 8), (44, 20, 3, 5, 5, 7), (45, 19, 1, 6, 6, 6), (45, 21, 5, 5, 5, 6),
  (46, 20, 2, 6, 6, 6), (46, 21, 4, 5, 6, 6), (47, 20, 2, 5, 6, 7), (47, 21, 4, 5, 5, 7),
  (48, 20, 3, 3, 7, 7)
]

private def cChunk3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (48, 21, 3, 6, 6, 6), (49, 20, 2, 4, 7, 7), (49, 21, 3, 5, 6, 7), (50, 20, 2, 4, 6, 8),
  (50, 22, 5, 5, 6, 6), (51, 21, 3, 4, 7, 7), (51, 22, 4, 6, 6, 6), (52, 21, 2, 6, 6, 7),
  (52, 22, 4, 5, 6, 7), (53, 21, 2, 5, 7, 7), (54, 19, 1, 3, 6, 9), (54, 21, 2, 5, 6, 8),
  (54, 22, 3, 6, 6, 7), (55, 21, 3, 3, 7, 8), (55, 23, 5, 6, 6, 6), (56, 22, 3, 5, 6, 8),
  (56, 23, 5, 5, 6, 7), (57, 21, 1, 6, 7, 7), (57, 23, 4, 6, 6, 7), (58, 22, 2, 6, 7, 7),
  (58, 23, 4, 5, 7, 7), (59, 22, 2, 6, 6, 8), (59, 23, 4, 5, 6, 8), (60, 22, 2, 5, 7, 8),
  (60, 24, 6, 6, 6, 6), (61, 23, 3, 6, 6, 8), (61, 24, 5, 6, 6, 7), (62, 23, 3, 5, 7, 8),
  (62, 24, 5, 5, 7, 7), (63, 23, 4, 4, 6, 9), (63, 24, 4, 6, 7, 7), (64, 23, 2, 7, 7, 7),
  (64, 24, 4, 6, 6, 8), (65, 23, 2, 6, 7, 8), (65, 24, 4, 5, 7, 8), (66, 23, 3, 4, 7, 9),
  (66, 25, 6, 6, 6, 7), (67, 24, 3, 6, 7, 8), (67, 25, 5, 6, 7, 7), (68, 24, 4, 4, 8, 8),
  (68, 25, 5, 6, 6, 8), (69, 24, 3, 5, 8, 8), (69, 25, 4, 7, 7, 7), (70, 24, 3, 5, 7, 9),
  (70, 25, 4, 6, 7, 8), (71, 24, 2, 7, 7, 8), (71, 25, 5, 5, 6, 9), (72, 24, 2, 6, 8, 8),
  (72, 26, 6, 6, 7, 7)
]

private def cChunk4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (73, 25, 3, 7, 7, 8), (73, 26, 5, 7, 7, 7), (74, 25, 3, 6, 8, 8), (74, 26, 5, 6, 7, 8),
  (75, 25, 3, 6, 7, 9), (76, 24, 2, 6, 6, 10), (76, 26, 4, 7, 7, 8), (77, 25, 3, 5, 8, 9),
  (77, 26, 4, 6, 8, 8), (78, 25, 2, 7, 8, 8), (78, 27, 6, 7, 7, 7), (79, 25, 2, 7, 7, 9),
  (79, 27, 6, 6, 7, 8), (80, 26, 3, 7, 8, 8), (80, 27, 5, 7, 7, 8), (81, 26, 3, 7, 7, 9),
  (81, 27, 5, 6, 8, 8), (82, 26, 3, 6, 8, 9), (82, 27, 5, 6, 7, 9), (83, 25, 2, 5, 9, 9),
  (83, 27, 4, 7, 8, 8), (84, 26, 3, 6, 7, 10), (84, 28, 7, 7, 7, 7), (85, 27, 4, 6, 8, 9),
  (85, 28, 6, 7, 7, 8), (86, 27, 5, 5, 7, 10), (86, 28, 6, 6, 8, 8), (87, 27, 3, 8, 8, 8),
  (87, 28, 5, 7, 8, 8), (88, 27, 3, 7, 8, 9), (88, 28, 5, 7, 7, 9), (89, 27, 4, 5, 8, 10),
  (89, 28, 5, 6, 8, 9), (90, 27, 3, 6, 9, 9), (90, 28, 4, 8, 8, 8), (91, 27, 3, 6, 8, 10),
  (91, 29, 7, 7, 7, 8), (92, 28, 5, 5, 9, 9), (92, 29, 6, 7, 8, 8), (93, 28, 4, 6, 9, 9),
  (93, 29, 6, 7, 7, 9), (94, 28, 4, 6, 8, 10), (94, 29, 5, 8, 8, 8), (95, 28, 3, 8, 8, 9),
  (95, 29, 5, 7, 8, 9), (96, 28, 3, 7, 9, 9), (96, 29, 6, 6, 7, 10), (97, 28, 3, 7, 8, 10),
  (97, 29, 5, 6, 9, 9)
]

private def cChunk5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (98, 27, 2, 7, 7, 11), (98, 29, 4, 8, 8, 9), (98, 30, 7, 7, 8, 8), (99, 29, 4, 7, 9, 9),
  (99, 30, 6, 8, 8, 8), (100, 29, 4, 7, 8, 10), (100, 30, 6, 7, 8, 9), (101, 29, 5, 5, 9, 10),
  (102, 28, 2, 8, 8, 10), (102, 30, 5, 8, 8, 9), (103, 29, 3, 8, 9, 9), (103, 30, 5, 7, 9, 9),
  (104, 29, 3, 8, 8, 10), (104, 30, 5, 7, 8, 10), (105, 29, 3, 7, 9, 10), (105, 31, 7, 8, 8, 8),
  (106, 30, 4, 8, 9, 9), (106, 31, 7, 7, 8, 9), (107, 30, 4, 8, 8, 10), (107, 31, 6, 8, 8, 9),
  (108, 30, 4, 7, 9, 10), (108, 31, 6, 7, 9, 9), (109, 29, 2, 9, 9, 9), (109, 31, 6, 7, 8, 10),
  (110, 30, 4, 7, 8, 11), (110, 31, 5, 8, 9, 9), (111, 30, 3, 9, 9, 9), (111, 31, 5, 8, 8, 10),
  (112, 30, 3, 8, 9, 10), (112, 32, 8, 8, 8, 8), (113, 31, 6, 6, 8, 11), (113, 32, 7, 8, 8, 9),
  (114, 31, 4, 9, 9, 9), (114, 32, 7, 7, 9, 9), (115, 31, 4, 8, 9, 10), (115, 32, 6, 8, 9, 9),
  (116, 31, 5, 6, 9, 11), (116, 32, 6, 8, 8, 10), (117, 31, 4, 7, 10, 10), (117, 32, 6, 7, 9, 10),
  (118, 31, 4, 7, 9, 11), (118, 32, 5, 9, 9, 9), (119, 31, 5, 6, 8, 12), (119, 32, 5, 8, 9, 10),
  (120, 31, 3, 9, 9, 10), (120, 33, 8, 8, 8, 9), (121, 32, 5, 7, 10, 10), (121, 33, 7, 8, 9, 9),
  (122, 32, 5, 7, 9, 11)
]

private def cChunk6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (122, 33, 7, 8, 8, 10), (123, 32, 4, 9, 9, 10), (123, 33, 6, 9, 9, 9), (124, 32, 4, 8, 10, 10),
  (124, 33, 6, 8, 9, 10), (125, 32, 4, 8, 9, 11), (125, 33, 7, 7, 8, 11), (126, 31, 3, 7, 9, 12),
  (126, 33, 6, 7, 10, 10), (127, 32, 4, 7, 10, 11), (127, 33, 5, 9, 9, 10), (128, 32, 4, 8, 8, 12),
  (128, 34, 8, 8, 9, 9), (129, 33, 5, 8, 9, 11), (129, 34, 7, 9, 9, 9), (130, 33, 6, 6, 10, 11),
  (130, 34, 7, 8, 9, 10), (131, 33, 5, 7, 10, 11), (132, 32, 4, 6, 10, 12), (132, 34, 6, 9, 9, 10),
  (133, 33, 4, 9, 9, 11), (133, 34, 6, 8, 10, 10), (134, 33, 4, 8, 10, 11), (134, 34, 6, 8, 9, 11),
  (135, 33, 5, 6, 11, 11), (136, 32, 2, 10, 10, 10), (136, 34, 5, 9, 10, 10), (136, 35, 8, 9, 9, 9),
  (137, 34, 5, 9, 9, 11), (137, 35, 8, 8, 9, 10), (138, 34, 5, 8, 10, 11), (138, 35, 7, 9, 9, 10),
  (139, 33, 3, 9, 10, 11), (139, 35, 7, 8, 10, 10), (140, 34, 5, 8, 9, 12), (140, 35, 7, 8, 9, 11),
  (141, 34, 4, 10, 10, 10), (141, 35, 6, 9, 10, 10), (142, 34, 4, 9, 10, 11), (142, 35, 6, 9, 9, 11),
  (143, 33, 5, 5, 10, 13), (143, 35, 6, 8, 10, 11), (144, 34, 4, 8, 11, 11), (144, 36, 9, 9, 9, 9),
  (145, 35, 5, 10, 10, 10), (145, 36, 8, 9, 9, 10)
]

private def cauchySmallChain : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  cChunk1 ++ (cChunk2 ++ (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6))))

private def nodeOk (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, s, x1, x2, x3, x4) := e
  (tri x1 + tri x2 + tri x3 + tri x4 == a) && (x1 + x2 + x3 + x4 == s)

private def stepOk (p q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (pa, ps, _, _, _, _) := p
  let (a, s, _, _, _, _) := q
  ((a == pa) && (ps < s) && (s ≤ ps + 2)) || ((a == pa + 1) && (s + 1 ≤ ps))

private def chainOk : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [x] => nodeOk x
  | x :: y :: rest => nodeOk x && stepOk x y && chainOk (y :: rest)

private lemma chainOk_append {L1 L2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} (h1 : L1 ≠ []) (h2 : L2 ≠ [])
    (ho1 : chainOk L1 = true) (ho2 : chainOk L2 = true)
    (hstep : stepOk (L1.getLast h1) (L2.head h2) = true) :
    chainOk (L1 ++ L2) = true := by
  induction L1 with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases L2 with
      | nil => contradiction
      | cons y ys =>
        simp only [List.singleton_append, chainOk, Bool.and_eq_true] at ho1 ho2 hstep ⊢
        exact ⟨⟨ho1, hstep⟩, ho2⟩
    | cons z zs =>
      simp only [List.cons_append, chainOk, Bool.and_eq_true] at ho1 ⊢
      refine ⟨ho1.1, ih (List.cons_ne_nil z zs) ho1.2 ?_⟩
      simpa [List.getLast_cons (List.cons_ne_nil z zs)] using hstep

private lemma c1_ne : cChunk1 ≠ [] := by decide
private lemma c2_ne : cChunk2 ≠ [] := by decide
private lemma c3_ne : cChunk3 ≠ [] := by decide
private lemma c4_ne : cChunk4 ≠ [] := by decide
private lemma c5_ne : cChunk5 ≠ [] := by decide
private lemma c6_ne : cChunk6 ≠ [] := by decide

private lemma cauchySmallChain_ok : chainOk cauchySmallChain = true := by
  have ho1 : chainOk cChunk1 = true := by decide
  have ho2 : chainOk cChunk2 = true := by decide
  have ho3 : chainOk cChunk3 = true := by decide
  have ho4 : chainOk cChunk4 = true := by decide
  have ho5 : chainOk cChunk5 = true := by decide
  have ho6 : chainOk cChunk6 = true := by decide
  have hs56 : stepOk (cChunk5.getLast c5_ne) (cChunk6.head c6_ne) = true := by decide
  have ho56 : chainOk (cChunk5 ++ cChunk6) = true := chainOk_append c5_ne c6_ne ho5 ho6 hs56
  have h56ne : cChunk5 ++ cChunk6 ≠ [] := List.append_ne_nil_of_left_ne_nil c5_ne _
  have hs45 : stepOk (cChunk4.getLast c4_ne) ((cChunk5 ++ cChunk6).head h56ne) = true := by
    rw [List.head_append_of_ne_nil c5_ne]; decide
  have ho456 : chainOk (cChunk4 ++ (cChunk5 ++ cChunk6)) = true :=
    chainOk_append c4_ne h56ne ho4 ho56 hs45
  have h456ne : cChunk4 ++ (cChunk5 ++ cChunk6) ≠ [] := List.append_ne_nil_of_left_ne_nil c4_ne _
  have hs34 : stepOk (cChunk3.getLast c3_ne) ((cChunk4 ++ (cChunk5 ++ cChunk6)).head h456ne) = true := by
    rw [List.head_append_of_ne_nil c4_ne]; decide
  have ho3456 : chainOk (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6))) = true :=
    chainOk_append c3_ne h456ne ho3 ho456 hs34
  have h3456ne : cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6)) ≠ [] := List.append_ne_nil_of_left_ne_nil c3_ne _
  have hs23 : stepOk (cChunk2.getLast c2_ne) ((cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6))).head h3456ne) = true := by
    rw [List.head_append_of_ne_nil c3_ne]; decide
  have ho23456 : chainOk (cChunk2 ++ (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6)))) = true :=
    chainOk_append c2_ne h3456ne ho2 ho3456 hs23
  have h23456ne : cChunk2 ++ (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6))) ≠ [] := List.append_ne_nil_of_left_ne_nil c2_ne _
  have hs12 : stepOk (cChunk1.getLast c1_ne) ((cChunk2 ++ (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6)))).head h23456ne) = true := by
    rw [List.head_append_of_ne_nil c2_ne]; decide
  exact chainOk_append c1_ne h23456ne ho1 ho23456 hs12

private lemma chain_covers_aux (m : ℕ) (hm : 3 ≤ m) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
      (aEnd sEnd : ℕ),
      chainOk (x :: L) = true →
      (x :: L).getLast (List.cons_ne_nil _ _) = (aEnd, sEnd, ((x :: L).getLast (List.cons_ne_nil _ _)).2.2) →
      ∀ n : ℕ, m * x.1 + x.2.1 ≤ n → n ≤ m * aEnd + sEnd + (m - 2) →
        ∃ x1 x2 x3 x4 r : ℕ, r ≤ m - 2 ∧
          n = polygonalNumber (m + 2) x1 + polygonalNumber (m + 2) x2 +
              polygonalNumber (m + 2) x3 + polygonalNumber (m + 2) x4 + r := by
  intro L
  induction L with
  | nil =>
    intro x aEnd sEnd hok hlast n hlo hhi
    simp only [chainOk, nodeOk, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [List.getLast_singleton] at hlast
    rcases x with ⟨a, s, x1, x2, x3, x4⟩
    have ha_eq : a = aEnd := congrArg Prod.fst hlast
    have hs_eq : s = sEnd := congrArg (fun t => t.2.1) hlast
    subst ha_eq hs_eq
    dsimp only at hlo hok
    refine ⟨x1, x2, x3, x4, n - (m * a + s), by omega, ?_⟩
    simp only [polygonalNumber_eq_tri, show m + 2 - 2 = m by omega]
    have hcalc :
        (m * tri x1 + x1) + (m * tri x2 + x2) + (m * tri x3 + x3) + (m * tri x4 + x4) =
          m * (tri x1 + tri x2 + tri x3 + tri x4) + (x1 + x2 + x3 + x4) := by ring
    rw [hcalc, hok.1, hok.2]
    omega
  | cons y rest ih =>
    intro x aEnd sEnd hok hlast n hlo hhi
    simp only [chainOk, nodeOk, stepOk, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨hxnode, hstep⟩, hrest⟩
    rcases x with ⟨xa, xs, x1, x2, x3, x4⟩
    rcases y with ⟨ya, ys, y1, y2, y3, y4⟩
    dsimp only at hstep hlo hhi hlast ⊢
    have hstep_le : m * ya + ys ≤ m * xa + xs + (m - 1) := by
      rcases hstep with ⟨⟨ha, _⟩, hs⟩ | ⟨ha, hs⟩
      · rw [ha]; omega
      · rw [ha]
        have : m * (xa + 1) = m * xa + m := by ring
        omega
    by_cases hcur : n ≤ m * xa + xs + (m - 2)
    · dsimp only at hxnode
      refine ⟨x1, x2, x3, x4, n - (m * xa + xs), by omega, ?_⟩
      simp only [polygonalNumber_eq_tri, show m + 2 - 2 = m by omega]
      have hcalc :
          (m * tri x1 + x1) + (m * tri x2 + x2) + (m * tri x3 + x3) + (m * tri x4 + x4) =
            m * (tri x1 + tri x2 + tri x3 + tri x4) + (x1 + x2 + x3 + x4) := by ring
      rw [hcalc, hxnode.1, hxnode.2]
      omega
    · have hlast' : ((ya, ys, y1, y2, y3, y4) :: rest).getLast (List.cons_ne_nil _ _) =
          (aEnd, sEnd, (((ya, ys, y1, y2, y3, y4) :: rest).getLast (List.cons_ne_nil _ _)).2.2) := by
        simpa [List.getLast_cons (List.cons_ne_nil _ rest)] using hlast
      exact ih (ya, ys, y1, y2, y3, y4) aEnd sEnd hrest hlast' n (by dsimp only; omega) hhi

/-- For all `m ≥ 3` and `n ≤ 145 * m`, `n` is a sum of 4 `(m + 2)`-gonal numbers plus `r ≤ m - 2`. -/
theorem cauchy_strong_small (m n : ℕ) (hm : 3 ≤ m) (hn : n ≤ 145 * m) :
    ∃ x1 x2 x3 x4 r : ℕ, r ≤ m - 2 ∧
      n = polygonalNumber (m + 2) x1 + polygonalNumber (m + 2) x2 +
          polygonalNumber (m + 2) x3 + polygonalNumber (m + 2) x4 + r := by
  have h1ne : cChunk1 ≠ [] := by decide
  have h2ne : cChunk2 ≠ [] := by decide
  have h3ne : cChunk3 ≠ [] := by decide
  have h4ne : cChunk4 ≠ [] := by decide
  have h5ne : cChunk5 ≠ [] := by decide
  have h6ne : cChunk6 ≠ [] := by decide
  have hhd_all : cauchySmallChain.head? = some (0, 0, 0, 0, 0, 0) := by
    dsimp only [cauchySmallChain]
    rw [List.head?_append_of_ne_nil _ h1ne]
    decide
  have hgl_all : cauchySmallChain.getLast? = some (145, 36, 8, 9, 9, 10) := by
    dsimp only [cauchySmallChain]
    rw [List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil h2ne _)]
    rw [List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil h3ne _)]
    rw [List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil h4ne _)]
    rw [List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil h5ne _)]
    rw [List.getLast?_append_of_ne_nil _ h6ne]
    decide
  cases hc : cauchySmallChain with
  | nil =>
    rw [hc] at hhd_all; simp at hhd_all
  | cons x rest =>
    have hok : chainOk (x :: rest) = true := hc ▸ cauchySmallChain_ok
    have hx_start : x.1 = 0 ∧ x.2.1 = 0 := by
      rw [hc] at hhd_all
      have hx_eq : x = (0, 0, 0, 0, 0, 0) := Option.some.inj hhd_all
      rw [hx_eq]; exact ⟨rfl, rfl⟩
    have hlast_eq : (x :: rest).getLast (List.cons_ne_nil _ _) = (145, 36, 8, 9, 9, 10) := by
      rw [hc, List.getLast?_eq_some_getLast (List.cons_ne_nil x rest)] at hgl_all
      exact Option.some.inj hgl_all
    refine chain_covers_aux m hm rest x 145 36 hok ?_ n (by rw [hx_start.1, hx_start.2]; omega) ?_
    · rw [hlast_eq]
    · have : m * 145 = 145 * m := by ring
      omega

/-! ### Part 5: Main Theorems -/

/-- **Strong Fermat–Cauchy Polygonal Number Theorem (`k ≥ 5`)**:
Every natural number `n` is a sum of four `k`-gonal numbers plus a remainder `r ≤ k - 4`. -/
theorem cauchy_polygonal_strong (k n : ℕ) (hk : 5 ≤ k) :
    ∃ x1 x2 x3 x4 r : ℕ, r ≤ k - 4 ∧
      n = polygonalNumber k x1 + polygonalNumber k x2 +
          polygonalNumber k x3 + polygonalNumber k x4 + r := by
  let m : ℕ := k - 2
  have hm : 3 ≤ m := by omega
  have hk_eq : m + 2 = k := by omega
  have hres : ∃ x1 x2 x3 x4 r : ℕ, r ≤ m - 2 ∧
      n = polygonalNumber (m + 2) x1 + polygonalNumber (m + 2) x2 +
          polygonalNumber (m + 2) x3 + polygonalNumber (m + 2) x4 + r := by
    by_cases h : n ≤ 145 * m
    · exact cauchy_strong_small m n hm h
    · exact cauchy_strong_large m n hm (by omega)
  obtain ⟨x1, x2, x3, x4, r, hr, hn⟩ := hres
  rw [hk_eq] at hn
  exact ⟨x1, x2, x3, x4, r, by omega, hn⟩

/-- **Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`)**:
For every integer `k ≥ 3` and every natural number `n`, there exist `k` natural numbers
whose `k`-gonal numbers sum to `n`. -/
theorem cauchy_polygonal_number_theorem (k n : ℕ) (hk : 3 ≤ k) :
    ∃ x : Fin k → ℕ, n = ∑ i : Fin k, polygonalNumber k (x i) := by
  by_cases h3 : k = 3
  · subst h3; exact cauchy_triangular n
  by_cases h4 : k = 4
  · subst h4; exact cauchy_square n
  have h5 : 5 ≤ k := by omega
  obtain ⟨x1, x2, x3, x4, r, hr, hn⟩ := cauchy_polygonal_strong k n h5
  let x : Fin k → ℕ := fun i =>
    if (i : ℕ) = 0 then x1
    else if (i : ℕ) = 1 then x2
    else if (i : ℕ) = 2 then x3
    else if (i : ℕ) = 3 then x4
    else if (i : ℕ) < 4 + r then 1
    else 0
  refine ⟨x, ?_⟩
  have hsum_eq :
      ∑ i : Fin k, polygonalNumber k (x i) =
        polygonalNumber k x1 + polygonalNumber k x2 +
        polygonalNumber k x3 + polygonalNumber k x4 + r := by
    have hsplit :
        ∀ (f : Fin k → ℕ),
          ∑ i : Fin k, f i = ∑ j ∈ Finset.range k, if h : j < k then f ⟨j, h⟩ else 0 := by
      intro f
      refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i _ => Finset.mem_range.mpr i.isLt)
        (fun i j _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [i.isLt])
    rw [hsplit]
    have hrange : Finset.range k =
        Finset.range 4 ∪ (Finset.Ico 4 (4 + r) ∪ Finset.Ico (4 + r) k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range 4) (Finset.Ico 4 (4 + r) ∪ Finset.Ico (4 + r) k) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hj1 hj2; omega
    have hdisj2 : Disjoint (Finset.Ico 4 (4 + r)) (Finset.Ico (4 + r) k) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Ico] at hj1 hj2; omega
    rw [hrange, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hs4 : ∑ j ∈ Finset.range 4, (if h : j < k then polygonalNumber k (x ⟨j, h⟩) else 0) =
        polygonalNumber k x1 + polygonalNumber k x2 +
        polygonalNumber k x3 + polygonalNumber k x4 := by
      simp [Finset.sum_range_succ, x, show 0 < k by omega, show 1 < k by omega,
        show 2 < k by omega, show 3 < k by omega]
    have hsr : ∑ j ∈ Finset.Ico 4 (4 + r), (if h : j < k then polygonalNumber k (x ⟨j, h⟩) else 0) = r := by
      have : ∀ j ∈ Finset.Ico 4 (4 + r),
          (if h : j < k then polygonalNumber k (x ⟨j, h⟩) else 0) = 1 := by
        intro j hj
        simp only [Finset.mem_Ico] at hj
        have hjk : j < k := by omega
        simp [hjk, x, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
          show j ≠ 3 by omega, hj.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico]; simp
    have hsz : ∑ j ∈ Finset.Ico (4 + r) k, (if h : j < k then polygonalNumber k (x ⟨j, h⟩) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have hjk : j < k := hj.2
      simp [hjk, x, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show ¬(j < 4 + r) by omega]
    rw [hs4, hsr, hsz]; omega
  rw [hsum_eq]; exact hn

end PolygonalNumber
