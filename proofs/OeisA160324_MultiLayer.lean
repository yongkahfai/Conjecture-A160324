module

public import FormalConjectures.OEIS.«160324»
public import GaussEureka
public import OeisA160324_Target1
public import OeisA160324_Quadratic
public import OeisA160324_SuperQuadratic
public import OeisA160324_SquareDivisors
public import LegendreThreeSquares

/-!
# OEIS A160324 Phase 5 (`v4.0`) — Multi-Q / R₃ Balancing, Sharpened `conjecture2`, & `conjecture1` Density Boost

Building strictly on the five immutable `v3.1` proof modules and the complete
`LegendreThreeSquares` module, we prove unconditionally (zero `sorry`, zero `native_decide`,
default `maxHeartbeats`, standard Lean axioms only):

## Part A: `R₃` Orthogonal Balancing, Multi-Q Neighbor Bridge, & `conjecture4` up to `m * (m + 3)`
- `rot3_tri_balance`: universal norm-3 orthogonal transformation `R₃` preserving `tri a + tri b + tri c`
  for every canonical triple with `Q % 3 ≠ 2`.
- `skew_layer_bridged_by_neighbors`: formal multi-Q neighbor bridge lemma stitching `[Bmin prev, Bmax next + (m - 3)]`
  across an isolated skew layer `Q` whenever `Bmin next ≤ Bmax prev + (m - 2)`.
- `conjecture4_beyond_quadratic_v4`: `∀ m > 2, ∀ n ≤ m * (m + 3), Conjecture4At m n`, closing the
  unique `(a, 2, 2)` hole at `m = tri a` via the exact zero-remainder identity
  `p_{m+1}(a) + p_{m+2}(3) + p_{m+3}(0) = m² + 2m + a + 3`.

## Part B: Sharpened `conjecture2` Cubic & Super-Polynomial Degree-Doubling Tower
- `conjecture2_cubic_sharpened`: `∀ m ≥ 14, ∀ n ≤ m ^ 3, Conjecture2At m n` (4× stronger than `m³ / 4`).
- `conjecture2_degree_tower_sharpened`:
  `∀ t m n, max 128 (16 * (4 * t + 10) ^ 2) ≤ m → n ≤ 4 * m * (m / 8) ^ (2 ^ t) → Conjecture2At m n`
  (an `8^(2^t - 1)×` strengthening of `v3.1`'s `32 * m * (m / 64)^(2^t)`).

## Part C: Generic `Mod12Mat` Rotation Engine & `conjecture1` Density `0.34733% > 0.25%`
- Reusable parameterized theorems `conjecture4_of_rotation_cover_{0,2}split` and
  `conjecture1_of_rotation_cover_{0,2}split` verified by pure kernel `decide`.
- Four new unconditional positive-density progressions:
  - `d = 31`: `0 < a (961 * k + 160)` (2-way Weyl split, 23+23 matrices, density `1/961`).
  - `d = 43`: `0 < a (1849 * k + 308)` (2-way Weyl split, 23+20 matrices, density `1/1849`).
  - `d = 53`: `0 < a (2809 * k + 468)` (2-way Weyl split, 19+17 matrices, density `1/2809`).
  - `d = 55`: `0 < a (3025 * k + 504)` (0-split Weyl cover, 22 matrices, density `1/3025`).
- Combined with `v3.1`'s `d = 49` and `d = 35`, `conjecture1_union_density_gt_quarter_percent`
  certifies exact inclusion-exclusion asymptotic density `65409522221 / 18832103971373 ≈ 0.34733% > 0.25%`.
-/

@[expose] public section

namespace OeisA160324

/-! ### Part A: `R₃` Orthogonal Balancing, Multi-Q Neighbor Bridge & `conjecture4` up to `m * (m + 3)` -/

private lemma tri_mono_ml {x y : ℕ} (h : x ≤ y) : tri x ≤ tri y := by
  have h1 := two_mul_tri x
  have h2 := two_mul_tri y
  have h3 : x * (x - 1) ≤ y * (y - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

private lemma two_mul_tri_int_ml (x : ℕ) : (2 : ℤ) * (tri x : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  have h := two_mul_tri x
  cases x with
  | zero => simp [tri]
  | succ k =>
    have hc : ((2 * tri (k + 1) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hc ⊢; linarith

private lemma covers_tri_window_ml (m x1 x2 x3 v n : ℕ) (hm : 1 ≤ m)
    (hv : (m - 1) * (tri x1 + tri x2 + tri x3) + (tri x2 + 2 * tri x3) + (x1 + x2 + x3) = v)
    (hlo : v ≤ n) (hhi : n ≤ v + (m - 3)) :
    Conjecture4At m n := by
  have heq : polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 = v := by
    rw [three_polygonal_decomp m x1 x2 x3 hm, hv]
  exact covers_window m x1 x2 x3 n (by rw [heq]; exact hlo) (by rw [heq]; exact hhi)

private lemma sort_canonical_of_odd_sum_sq {u v w : ℤ} {Q : ℕ}
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hw : w % 2 = 1)
    (hsq : u ^ 2 + v ^ 2 + w ^ 2 = 8 * (Q : ℤ) + 3) :
    ∃ a' b' c' : ℕ, Canonical a' b' c' ∧ tri a' + tri b' + tri c' = Q := by
  let norm1 (x : ℕ) : ℕ := if x = 1 then 0 else x
  let x1 := norm1 ((u.natAbs + 1) / 2)
  let x2 := norm1 ((v.natAbs + 1) / 2)
  let x3 := norm1 ((w.natAbs + 1) / 2)
  have hodd_tri : ∀ t : ℤ, t % 2 = 1 → 8 * (tri (norm1 ((t.natAbs + 1) / 2)) : ℤ) + 1 = t ^ 2 := by
    intro t ht
    have hta : t.natAbs % 2 = 1 := by omega
    have h1 := two_mul_tri_int_ml (norm1 ((t.natAbs + 1) / 2))
    have hnt : tri (norm1 ((t.natAbs + 1) / 2)) = tri ((t.natAbs + 1) / 2) := by
      dsimp only [norm1]; split_ifs with h <;> simp [h, tri_zero, tri_one]
    rw [hnt]
    have h2 := two_mul_tri_int_ml ((t.natAbs + 1) / 2)
    have hta_eq : (t.natAbs : ℤ) = 2 * (((t.natAbs + 1) / 2 : ℕ) : ℤ) - 1 := by omega
    have hsq_eq : (t.natAbs : ℤ) ^ 2 = t ^ 2 := by
      have := sq_abs t; simp
    nlinarith
  have hsum_z : (tri x1 : ℤ) + (tri x2 : ℤ) + (tri x3 : ℤ) = (Q : ℤ) := by
    have h1 := hodd_tri u hu
    have h2 := hodd_tri v hv
    have h3 := hodd_tri w hw
    linarith
  have hsum : tri x1 + tri x2 + tri x3 = Q := by exact_mod_cast hsum_z
  have hne1 : ∀ x : ℕ, norm1 x ≠ 1 := fun x => by dsimp only [norm1]; split_ifs <;> omega
  have h1 : x1 ≠ 1 := hne1 _
  have h2 : x2 ≠ 1 := hne1 _
  have h3 : x3 ≠ 1 := hne1 _
  by_cases h12 : x2 ≤ x1
  · by_cases h23 : x3 ≤ x2
    · exact ⟨x1, x2, x3, ⟨h12, h23, h1, h2, h3⟩, hsum⟩
    · by_cases h13 : x3 ≤ x1
      · exact ⟨x1, x3, x2, ⟨h13, le_of_not_ge h23, h1, h3, h2⟩, by omega⟩
      · exact ⟨x3, x1, x2, ⟨le_of_not_ge h13, h12, h3, h1, h2⟩, by omega⟩
  · by_cases h13 : x3 ≤ x1
    · exact ⟨x2, x1, x3, ⟨le_of_not_ge h12, h13, h2, h1, h3⟩, by omega⟩
    · by_cases h23 : x3 ≤ x2
      · exact ⟨x2, x3, x1, ⟨h23, le_of_not_ge h13, h2, h3, h1⟩, by omega⟩
      · exact ⟨x3, x2, x1, ⟨le_of_not_ge h23, le_of_not_ge h12, h3, h2, h1⟩, by omega⟩

/-- **Universal `R₃` Orthogonal Triangular Balancing**:
For any canonical triple `(a, b, c)` with `Q = tri a + tri b + tri c` and `Q % 3 ≠ 2`,
there exist signs `ε₂, ε₃ ∈ {-1, 1}` such that the orthogonal reflection-rotation
`R₃ = (1/3) [[2, 2, -1], [2, -1, 2], [-1, 2, 2]]` maps `(2a - 1, ε₂(2b - 1), ε₃(2c - 1))`
to an exact odd integer triple `(u', v', w')` yielding a canonical representation of `Q`. -/
theorem rot3_tri_balance (a b c : ℕ) (_hcan : Canonical a b c)
    (hmod : (tri a + tri b + tri c) % 3 ≠ 2) :
    ∃ (e2 e3 : ℤ) (u' v' w' : ℤ) (a' b' c' : ℕ),
      (e2 = 1 ∨ e2 = -1) ∧ (e3 = 1 ∨ e3 = -1) ∧
      3 * u' = 2 * (2 * (a : ℤ) - 1) + 2 * (e2 * (2 * (b : ℤ) - 1)) - (e3 * (2 * (c : ℤ) - 1)) ∧
      3 * v' = 2 * (2 * (a : ℤ) - 1) - (e2 * (2 * (b : ℤ) - 1)) + 2 * (e3 * (2 * (c : ℤ) - 1)) ∧
      3 * w' = -(2 * (a : ℤ) - 1) + 2 * (e2 * (2 * (b : ℤ) - 1)) + 2 * (e3 * (2 * (c : ℤ) - 1)) ∧
      u' ^ 2 + v' ^ 2 + w' ^ 2 = 8 * ((tri a + tri b + tri c : ℕ) : ℤ) + 3 ∧
      Canonical a' b' c' ∧ tri a' + tri b' + tri c' = tri a + tri b + tri c := by
  let Q := tri a + tri b + tri c
  let u0 : ℤ := 2 * (a : ℤ) - 1
  let v0 : ℤ := 2 * (b : ℤ) - 1
  let w0 : ℤ := 2 * (c : ℤ) - 1
  have hsq0 : u0 ^ 2 + v0 ^ 2 + w0 ^ 2 = 8 * (Q : ℤ) + 3 := by
    have h1 := two_mul_tri_int_ml a
    have h2 := two_mul_tri_int_ml b
    have h3 := two_mul_tri_int_ml c
    dsimp only [u0, v0, w0, Q]; push_cast; linarith
  have hex_signs : ∃ e2 e3 : ℤ, (e2 = 1 ∨ e2 = -1) ∧ (e3 = 1 ∨ e3 = -1) ∧
      (u0 + e2 * v0 + e3 * w0) % 3 = 0 := by
    have hmod3 : (u0 ^ 2 + v0 ^ 2 + w0 ^ 2) % 3 ≠ 1 := by omega
    let r1 : ℤ := u0 % 3; let r2 : ℤ := v0 % 3; let r3 : ℤ := w0 % 3
    have hcongr : ∀ a b : ℤ, a % 3 = b % 3 → (a ^ 2 % 3 = b ^ 2 % 3) := by
      intro a b hab; rw [sq, sq, Int.mul_emod, Int.mul_emod b b, hab]
    have hsum_r : (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) % 3 ≠ 1 := by
      have h1 : u0 ^ 2 % 3 = r1 ^ 2 % 3 := hcongr u0 r1 (Int.emod_emod u0 3).symm
      have h2 : v0 ^ 2 % 3 = r2 ^ 2 % 3 := hcongr v0 r2 (Int.emod_emod v0 3).symm
      have h3 : w0 ^ 2 % 3 = r3 ^ 2 % 3 := hcongr w0 r3 (Int.emod_emod w0 3).symm
      omega
    have hlin_r : ∀ e2 e3 : ℤ, (r1 + e2 * r2 + e3 * r3) % 3 = 0 →
        (u0 + e2 * v0 + e3 * w0) % 3 = 0 := by
      intro e2 e3 hr
      have : (u0 + e2 * v0 + e3 * w0) % 3 = (r1 + e2 * r2 + e3 * r3) % 3 := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have hd1 : (3 : ℤ) ∣ u0 - r1 := ⟨u0 / 3, by dsimp only [r1]; linarith [Int.mul_ediv_add_emod u0 3]⟩
        have hd2 : (3 : ℤ) ∣ v0 - r2 := ⟨v0 / 3, by dsimp only [r2]; linarith [Int.mul_ediv_add_emod v0 3]⟩
        have hd3 : (3 : ℤ) ∣ w0 - r3 := ⟨w0 / 3, by dsimp only [r3]; linarith [Int.mul_ediv_add_emod w0 3]⟩
        have heq : (u0 + e2 * v0 + e3 * w0) - (r1 + e2 * r2 + e3 * r3) =
            (u0 - r1) + e2 * (v0 - r2) + e3 * (w0 - r3) := by ring
        rw [heq]; exact Int.emod_eq_zero_of_dvd (dvd_add (dvd_add hd1 (dvd_mul_of_dvd_right hd2 e2)) (dvd_mul_of_dvd_right hd3 e3))
      omega
    have hfin : ∀ x y z : Fin 3, (x.val ^ 2 + y.val ^ 2 + z.val ^ 2) % 3 ≠ 1 →
        (x.val + y.val + z.val) % 3 = 0 ∨ (x.val + 2 * y.val + z.val) % 3 = 0 ∨
        (x.val + y.val + 2 * z.val) % 3 = 0 ∨ (x.val + 2 * y.val + 2 * z.val) % 3 = 0 := by decide
    have hr1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 := by dsimp only [r1]; omega
    have hr2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 := by dsimp only [r2]; omega
    have hr3 : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by dsimp only [r3]; omega
    let fx : Fin 3 := ⟨r1.toNat, by omega⟩
    let fy : Fin 3 := ⟨r2.toNat, by omega⟩
    let fz : Fin 3 := ⟨r3.toNat, by omega⟩
    have hfx : (fx.val : ℤ) = r1 := by dsimp only [fx]; omega
    have hfy : (fy.val : ℤ) = r2 := by dsimp only [fy]; omega
    have hfz : (fz.val : ℤ) = r3 := by dsimp only [fz]; omega
    have hfin_ne : (fx.val ^ 2 + fy.val ^ 2 + fz.val ^ 2) % 3 ≠ 1 := by
      intro heq; apply hsum_r
      have : ((fx.val ^ 2 + fy.val ^ 2 + fz.val ^ 2 : ℕ) : ℤ) % 3 = 1 := by exact_mod_cast heq
      push_cast at this; rw [hfx, hfy, hfz] at this; exact this
    rcases hfin fx fy fz hfin_ne with h | h | h | h
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, hlin_r 1 1 (by
        have hz : ((fx.val + fy.val + fz.val : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast h
        push_cast at hz; rw [hfx, hfy, hfz] at hz; omega)⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, hlin_r (-1) 1 (by
        have hz : ((fx.val + 2 * fy.val + fz.val : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast h
        push_cast at hz; rw [hfx, hfy, hfz] at hz; omega)⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, hlin_r 1 (-1) (by
        have hz : ((fx.val + fy.val + 2 * fz.val : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast h
        push_cast at hz; rw [hfx, hfy, hfz] at hz; omega)⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, hlin_r (-1) (-1) (by
        have hz : ((fx.val + 2 * fy.val + 2 * fz.val : ℕ) : ℤ) % 3 = 0 := by exact_mod_cast h
        push_cast at hz; rw [hfx, hfy, hfz] at hz; omega)⟩
  obtain ⟨e2, e3, he2, he3, hsum3⟩ := hex_signs
  let v : ℤ := e2 * v0
  let w : ℤ := e3 * w0
  have hd1 : (3 : ℤ) ∣ (2 * u0 + 2 * v - w) := by omega
  have hd2 : (3 : ℤ) ∣ (2 * u0 - v + 2 * w) := by omega
  have hd3 : (3 : ℤ) ∣ (-u0 + 2 * v + 2 * w) := by omega
  obtain ⟨u', hu'⟩ := hd1
  obtain ⟨v', hv'⟩ := hd2
  obtain ⟨w', hw'⟩ := hd3
  have hsq' : u' ^ 2 + v' ^ 2 + w' ^ 2 = 8 * (Q : ℤ) + 3 := by
    have he2_sq : e2 ^ 2 = 1 := by rcases he2 with rfl | rfl <;> norm_num
    have he3_sq : e3 ^ 2 = 1 := by rcases he3 with rfl | rfl <;> norm_num
    have h9 : 9 * (u' ^ 2 + v' ^ 2 + w' ^ 2) = 9 * (u0 ^ 2 + v ^ 2 + w ^ 2) := by
      have : (3 * u') ^ 2 + (3 * v') ^ 2 + (3 * w') ^ 2 = 9 * (u0 ^ 2 + v ^ 2 + w ^ 2) := by
        rw [← hu', ← hv', ← hw']; ring
      linarith
    have hvw_sq : v ^ 2 = v0 ^ 2 ∧ w ^ 2 = w0 ^ 2 := by
      refine ⟨?_, ?_⟩
      · dsimp only [v]; rw [mul_pow, he2_sq, one_mul]
      · dsimp only [w]; rw [mul_pow, he3_sq, one_mul]
    linarith
  have hv_odd : v % 2 = 1 := by rcases he2 with rfl | rfl <;> (dsimp only [v, v0]; omega)
  have hw_odd : w % 2 = 1 := by rcases he3 with rfl | rfl <;> (dsimp only [w, w0]; omega)
  have hu0_odd : u0 % 2 = 1 := by dsimp only [u0]; omega
  have hu'_odd : u' % 2 = 1 := by omega
  have hv'_odd : v' % 2 = 1 := by omega
  have hw'_odd : w' % 2 = 1 := by omega
  obtain ⟨a', b', c', hcan', hsum'⟩ := sort_canonical_of_odd_sum_sq hu'_odd hv'_odd hw'_odd hsq'
  exact ⟨e2, e3, u', v', w', a', b', c', he2, he3, hu'.symm, hv'.symm, hw'.symm, hsq', hcan', hsum'⟩

/-- **Multi-Q Neighbor Bridge Lemma**: whenever non-skew canonical layers `Q - 1` and `Q + 1`
satisfy `Bmin m a_next b_next c_next ≤ Bmax m a_prev b_prev c_prev + (m - 2)`, their union
covers `[Bmin m a_prev b_prev c_prev, Bmax m a_next b_next c_next + (m - 3)]` with zero gaps
even if the intermediate layer `Q` is skew-only. -/
theorem skew_layer_bridged_by_neighbors (m a_prev b_prev c_prev a_next b_next c_next : ℕ) (hm : 3 ≤ m)
    (hprev : ∀ n, Bmin m a_prev b_prev c_prev ≤ n → n ≤ Bmax m a_prev b_prev c_prev + (m - 3) → Conjecture4At m n)
    (hnext : ∀ n, Bmin m a_next b_next c_next ≤ n → n ≤ Bmax m a_next b_next c_next + (m - 3) → Conjecture4At m n)
    (hoverlap : Bmin m a_next b_next c_next ≤ Bmax m a_prev b_prev c_prev + (m - 2)) :
    ∀ n, Bmin m a_prev b_prev c_prev ≤ n → n ≤ Bmax m a_next b_next c_next + (m - 3) → Conjecture4At m n :=
  stitch_intervals hprev hnext hoverlap hm

/-- Exact single-point zero-remainder hole plug for `m = tri a` (`a ≥ 3`):
`p_{m+1}(a) + p_{m+2}(3) + p_{m+3}(0) = m² + 2m + a + 3`. -/
private lemma hole_plug_tri_m (a : ℕ) (ha : 3 ≤ a) :
    Conjecture4At (tri a) (tri a * tri a + 2 * tri a + a + 3) := by
  let m := tri a
  have hm3 : 3 ≤ m := by
    have := tri_mono_ml ha; simpa [tri_three] using this
  refine ⟨a, 3, 0, 0, by omega, ?_⟩
  rw [three_polygonal_decomp m a 3 0 (by omega), tri_three, tri_zero]
  dsimp only [m]
  have hm1 : tri a - 1 + 1 = tri a := by omega
  have hz : ((tri a * tri a + 2 * tri a + a + 3 : ℕ) : ℤ) =
      (((tri a - 1) * (tri a + 3 + 0) + (3 + 2 * 0) + (a + 3 + 0) : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_sub (by omega : 1 ≤ tri a)]
    ring
  have hnat : tri a * tri a + 2 * tri a + a + 3 =
      (tri a - 1) * (tri a + 3 + 0) + (3 + 2 * 0) + (a + 3 + 0) := by exact_mod_cast hz
  exact hnat

/-- Single-`Q` covering lemma for `m ≥ 8`, `Q = m + 3`, and ANY non-skew canonical triple,
covering `[Bmin m a b c, min (Bmax m a b c + (m - 3)) (m * (m + 3))]`. -/
private lemma canonical_covers_m_add_three (m a b c : ℕ) (hm : 8 ≤ m)
    (hcan : Canonical a b c) (hns : ¬ (b = 0 ∧ c = 0))
    (hQ_eq : tri a + tri b + tri c = m + 3) :
    ∀ n, Bmin m a b c ≤ n → n ≤ min (Bmax m a b c + (m - 3)) (m * (m + 3)) → Conjecture4At m n := by
  have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono_ml hcan.2.1, tri_mono_ml hcan.1⟩
  by_cases h6 : 2 * min (tri a - tri b) (tri b - tri c) ≤ m - 2 ∧
      tri a - tri b ≤ (tri b - tri c) + (m - 2) ∧
      tri b - tri c ≤ (tri a - tri b) + (m - 2)
  · intro n hlo hhi
    exact canonical_covers_of_six_perm m a b c (by omega) hcan h6.1 h6.2.1 h6.2.2
      n hlo (le_trans hhi (min_le_left _ _))
  · have hmin_ok : 2 * min (tri a - tri b) (tri b - tri c) ≤ m - 2 := by
      by_contra hgt; push Not at hgt
      have hd1 : m - 1 ≤ 2 * (tri a - tri b) := by omega
      have hd2 : m - 1 ≤ 2 * (tri b - tri c) := by omega
      by_cases hm10 : 10 ≤ m
      · omega
      · have hm89 : m = 8 ∨ m = 9 := by omega
        have htb4 : tri b = 4 := by omega
        have : b = 3 := by
          by_contra hne; rcases (show b ≤ 2 ∨ 4 ≤ b by have := hcan.2.2.2.1; omega) with hle | hge
          · have := tri_mono_ml hle; simp [tri_two] at this; omega
          · have := tri_mono_ml hge; simp [show tri 4 = 6 by decide] at this; omega
        subst this; simp [tri_three] at htb4
    have hd2_ok : tri b - tri c ≤ (tri a - tri b) + (m - 2) := by omega
    have hd1_big : (tri b - tri c) + (m - 1) ≤ tri a - tri b := by omega
    have htb_le1 : tri b ≤ 1 := by omega
    have hb2 : b = 2 := by
      have h1 := hcan.2.2.2.1
      have h2 : b ≠ 0 := by intro hb0; have := hcan.2.1; omega
      by_contra hne; have : 3 ≤ b := by omega
      have := tri_mono_ml this; simp [tri_three] at this; omega
    have hc_cases : c = 0 ∨ c = 2 := by
      have hcb : c ≤ 2 := by have := hcan.2.1; omega
      have hc1 := hcan.2.2.2.2
      omega
    rcases hc_cases with rfl | rfl
    · -- (a, 2, 0), Q = m + 3, tri a = m + 2: (a, 1, 2) reaches past m * (m + 3)!
      subst hb2
      have hta_eq : tri a = m + 2 := by simp [tri_two, tri_zero] at hQ_eq; omega
      have h1 : ∀ n, (m - 1) * (m + 3) + a + 3 ≤ n →
          n ≤ (m - 1) * (m + 3) + a + 3 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m a 2 0 _ n (by omega)
          (by rw [hta_eq, tri_two, tri_zero]; ring) hlo hhi
      have h2 : ∀ n, (m - 1) * (m + 3) + a + 4 ≤ n →
          n ≤ (m - 1) * (m + 3) + a + 4 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m a 2 1 _ n (by omega)
          (by rw [hta_eq, tri_two, tri_one]; ring) hlo hhi
      have h3 : ∀ n, (m - 1) * (m + 3) + a + 5 ≤ n →
          n ≤ (m - 1) * (m + 3) + a + 5 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m a 1 2 _ n (by omega)
          (by rw [hta_eq, tri_one, tri_two]; ring) hlo hhi
      have h123 := stitch_intervals (stitch_intervals h1 h2 (by omega) (by omega)) h3 (by omega) (by omega)
      intro n hlo hhi
      have hBmin : Bmin m a 2 0 = (m - 1) * (m + 3) + a + 3 := by
        unfold Bmin; rw [hQ_eq, tri_two, tri_zero]; ring
      have hmul : (m - 1) * (m + 3) + (m + 3) = m * (m + 3) := by
        have : m - 1 + 1 = m := by omega
        calc (m - 1) * (m + 3) + (m + 3) = (m - 1 + 1) * (m + 3) := by ring
          _ = m * (m + 3) := by rw [this]
      have ha_ge1 : 1 ≤ a := by
        have := hcan.2.2.1; by_contra hlt; push Not at hlt
        have : a = 0 := by omega
        subst this; simp [tri_zero] at hta_eq
      have hn_le : n ≤ m * (m + 3) := le_trans hhi (min_le_right _ _)
      exact h123 n (by omega) (by omega)
    · -- (a, 2, 2), Q = m + 3, tri a = m + 1: (a, 2, 2) reaches past m * (m + 3)!
      subst hb2
      have hta_eq : tri a = m + 1 := by simp [tri_two] at hQ_eq; omega
      intro n hlo hhi
      have hBmin : Bmin m a 2 2 = (m - 1) * (m + 3) + a + 7 := by
        unfold Bmin; rw [hQ_eq, tri_two]; ring
      have hmul : (m - 1) * (m + 3) + (m + 3) = m * (m + 3) := by
        have : m - 1 + 1 = m := by omega
        calc (m - 1) * (m + 3) + (m + 3) = (m - 1 + 1) * (m + 3) := by ring
          _ = m * (m + 3) := by rw [this]
      have hn_le : n ≤ m * (m + 3) := le_trans hhi (min_le_right _ _)
      exact covers_tri_window_ml m a 2 2 (Bmin m a 2 2) n (by omega) rfl hlo (by omega)

/-- Single-`Q` covering lemma for `m ≥ 8`, `Q = m + 2`, covering `[Bmin, min (Bmax + m - 3) (m * (m + 3))]`,
using the exact hole plug `hole_plug_tri_m` when `m = tri a` and `(b, c) = (2, 2)`. -/
private lemma canonical_covers_m_add_two_ext (m a b c : ℕ) (hm : 8 ≤ m)
    (hcan : Canonical a b c) (hns : ¬ (b = 0 ∧ c = 0))
    (hQ_eq : tri a + tri b + tri c = m + 2) :
    ∀ n, Bmin m a b c ≤ n → n ≤ min (Bmax m a b c + (m - 3)) (m * (m + 3)) → Conjecture4At m n := by
  have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono_ml hcan.2.1, tri_mono_ml hcan.1⟩
  by_cases h6 : 2 * min (tri a - tri b) (tri b - tri c) ≤ m - 2 ∧
      tri a - tri b ≤ (tri b - tri c) + (m - 2) ∧
      tri b - tri c ≤ (tri a - tri b) + (m - 2)
  · intro n hlo hhi
    exact canonical_covers_of_six_perm m a b c (by omega) hcan h6.1 h6.2.1 h6.2.2
      n hlo (le_trans hhi (min_le_left _ _))
  · have hmin_ok : 2 * min (tri a - tri b) (tri b - tri c) ≤ m - 2 := by
      by_contra hgt; push Not at hgt
      have hd1 : m - 1 ≤ 2 * (tri a - tri b) := by omega
      have hd2 : m - 1 ≤ 2 * (tri b - tri c) := by omega
      by_cases hm10 : 10 ≤ m
      · omega
      · have hm89 : m = 8 ∨ m = 9 := by omega
        have htb4 : tri b = 4 := by omega
        have : b = 3 := by
          by_contra hne; rcases (show b ≤ 2 ∨ 4 ≤ b by have := hcan.2.2.2.1; omega) with hle | hge
          · have := tri_mono_ml hle; simp [tri_two] at this; omega
          · have := tri_mono_ml hge; simp [show tri 4 = 6 by decide] at this; omega
        subst this; simp [tri_three] at htb4
    have hd2_ok : tri b - tri c ≤ (tri a - tri b) + (m - 2) := by omega
    have hd1_big : (tri b - tri c) + (m - 1) ≤ tri a - tri b := by omega
    have htb_le1 : tri b ≤ 1 := by omega
    have hb2 : b = 2 := by
      have h1 := hcan.2.2.2.1
      have h2 : b ≠ 0 := by intro hb0; have := hcan.2.1; omega
      by_contra hne; have : 3 ≤ b := by omega
      have := tri_mono_ml this; simp [tri_three] at this; omega
    have hc_cases : c = 0 ∨ c = 2 := by
      have hcb : c ≤ 2 := by have := hcan.2.1; omega
      have hc1 := hcan.2.2.2.2
      omega
    rcases hc_cases with rfl | rfl
    · -- (a, 2, 0), Q = m + 2, tri a = m + 1: gap from a,1,2 (3) to 2,a,0 (m+1) is m-2 (closed by r<=m-3!)
      subst hb2
      have hta_eq : tri a = m + 1 := by simp [tri_two, tri_zero] at hQ_eq; omega
      let base0 := (m - 1) * (m + 2) + a + 2
      have h1 : ∀ n, base0 + 1 ≤ n → n ≤ base0 + 1 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m a 2 0 _ n (by omega)
          (by rw [hta_eq, tri_two, tri_zero]; dsimp only [base0]; ring) hlo hhi
      have h2 : ∀ n, base0 + 2 ≤ n → n ≤ base0 + 2 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m a 2 1 _ n (by omega)
          (by rw [hta_eq, tri_two, tri_one]; dsimp only [base0]; ring) hlo hhi
      have h3 : ∀ n, base0 + 3 ≤ n → n ≤ base0 + 3 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m a 1 2 _ n (by omega)
          (by rw [hta_eq, tri_one, tri_two]; dsimp only [base0]; ring) hlo hhi
      have h4 : ∀ n, base0 + (m + 1) ≤ n → n ≤ base0 + (m + 1) + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m 2 a 0 _ n (by omega)
          (by rw [hta_eq, tri_two, tri_zero]; dsimp only [base0]; ring) hlo hhi
      have h1234 := stitch_intervals
        (stitch_intervals (stitch_intervals h1 h2 (by omega) (by omega)) h3 (by omega) (by omega))
        h4 (by omega) (by omega)
      intro n hlo hhi
      have hBmin : Bmin m a 2 0 = base0 + 1 := by
        unfold Bmin; rw [hQ_eq, tri_two, tri_zero]; dsimp only [base0]; ring
      have hmul : (m - 1) * (m + 2) + (m + 2) = m * (m + 2) := by
        have : m - 1 + 1 = m := by omega
        calc (m - 1) * (m + 2) + (m + 2) = (m - 1 + 1) * (m + 2) := by ring
          _ = m * (m + 2) := by rw [this]
      have ha_ge2 : 2 ≤ a := by
        have := hcan.2.2.1; by_contra hlt; push Not at hlt
        have : a = 0 := by omega
        subst this; simp [tri_zero] at hta_eq
      have hn_le : n ≤ m * (m + 3) := le_trans hhi (min_le_right _ _)
      have hend : m * (m + 3) ≤ base0 + (m + 1) + (m - 3) := by
        dsimp only [base0]
        have hdist : m * (m + 3) = m * (m + 2) + m := by ring
        omega
      exact h1234 n (by omega) (le_trans hn_le hend)
    · -- (a, 2, 2), Q = m + 2, tri a = m: exact 1-line hole plug at m² + 2m + a + 3!
      subst hb2
      have hta_eq : tri a = m := by simp [tri_two] at hQ_eq; omega
      have ha3 : 3 ≤ a := by
        by_contra hlt; push Not at hlt
        have := tri_mono_ml (show a ≤ 2 by omega)
        simp [tri_two] at this; omega
      have h1 : ∀ n, (m - 1) * (m + 2) + a + 7 ≤ n →
          n ≤ (m - 1) * (m + 2) + a + 7 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m a 2 2 _ n (by omega)
          (by rw [hta_eq, tri_two]; ring) hlo hhi
      have h2 : ∀ n, (m - 1) * (m + 2) + m + a + 6 ≤ n →
          n ≤ (m - 1) * (m + 2) + m + a + 6 + (m - 3) → Conjecture4At m n :=
        fun n hlo hhi => covers_tri_window_ml m 2 a 2 _ n (by omega)
          (by rw [hta_eq, tri_two]; ring) hlo hhi
      have hmul : (m - 1) * (m + 2) + (m + 2) = m * (m + 2) := by
        have : m - 1 + 1 = m := by omega
        calc (m - 1) * (m + 2) + (m + 2) = (m - 1 + 1) * (m + 2) := by ring
          _ = m * (m + 2) := by rw [this]
      have hbase_eq : (m - 1) * (m + 2) = m * m + m - 2 := by
        have : (m - 1) * (m + 2) + 2 = m * m + m := by
          have : m - 1 + 1 = m := by omega
          nlinarith
        omega
      intro n hlo hhi
      have hBmin : Bmin m a 2 2 = (m - 1) * (m + 2) + a + 7 := by
        unfold Bmin; rw [hQ_eq, tri_two]; ring
      have hn_le : n ≤ m * (m + 3) := le_trans hhi (min_le_right _ _)
      by_cases c1 : n ≤ m * m + 2 * m + a + 2
      · exact h1 n (by omega) (by omega)
      · by_cases c2 : n = m * m + 2 * m + a + 3
        · subst c2
          have hplug := hole_plug_tri_m a ha3
          rwa [hta_eq] at hplug
        · have h2_hi : n ≤ (m - 1) * (m + 2) + m + a + 6 + (m - 3) := by
            have hdist : m * (m + 3) = m * m + 3 * m := by ring
            omega
          exact h2 n (by omega) h2_hi

private lemma canonical_covers_m_add_one (m a1 b1 c1 : ℕ) (hm8 : 8 ≤ m)
    (hcan1 : Canonical a1 b1 c1) (hns1 : ¬(b1 = 0 ∧ c1 = 0)) (hQ1 : tri a1 + tri b1 + tri c1 = m + 1) :
    ∀ n', Bmin m a1 b1 c1 ≤ n' → n' ≤ Bmax m a1 b1 c1 + (m - 3) → Conjecture4At m n' := by
  have hta1 : tri c1 ≤ tri b1 ∧ tri b1 ≤ tri a1 := ⟨tri_mono_ml hcan1.2.1, tri_mono_ml hcan1.1⟩
  by_cases hok : 2 * min (tri a1 - tri b1) (tri b1 - tri c1) ≤ m - 2 ∧
      tri a1 - tri b1 ≤ (tri b1 - tri c1) + (m - 2) ∧
      tri b1 - tri c1 ≤ (tri a1 - tri b1) + (m - 2)
  · exact canonical_covers_of_six_perm m a1 b1 c1 (by omega) hcan1 hok.1 hok.2.1 hok.2.2
  · have htb_le1 : tri b1 ≤ 1 := by omega
    have hb2 : b1 = 2 := by
      have h1 := hcan1.2.2.2.1
      have h2 : b1 ≠ 0 := by intro hb0; have := hcan1.2.1; exact hns1 ⟨hb0, by omega⟩
      by_contra hne; have : 3 ≤ b1 := by omega
      have := tri_mono_ml this; simp [tri_three] at this; omega
    have hc_c : c1 = 0 ∨ c1 = 2 := by have := hcan1.2.1; have := hcan1.2.2.2.2; omega
    rcases hc_c with hc0 | hc2'
    · subst hb2 hc0
      have hta1' : tri a1 = m := by simp [tri_two, tri_zero] at hQ1; omega
      have h1 : ∀ n', (m - 1) * (m + 1) + a1 + 3 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + a1 + 3 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m a1 2 0 _ n' (by omega)
          (by rw [hta1', tri_two, tri_zero]; ring) hl hh
      have h2 : ∀ n', (m - 1) * (m + 1) + a1 + 4 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + a1 + 4 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m a1 2 1 _ n' (by omega)
          (by rw [hta1', tri_two, tri_one]; ring) hl hh
      have h3 : ∀ n', (m - 1) * (m + 1) + a1 + 5 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + a1 + 5 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m a1 1 2 _ n' (by omega)
          (by rw [hta1', tri_one, tri_two]; ring) hl hh
      have h4 : ∀ n', (m - 1) * (m + 1) + m + a1 + 2 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + m + a1 + 2 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m 2 a1 0 _ n' (by omega)
          (by rw [hta1', tri_two, tri_zero]; ring) hl hh
      have h5 : ∀ n', (m - 1) * (m + 1) + m + a1 + 3 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + m + a1 + 3 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m 2 a1 1 _ n' (by omega)
          (by rw [hta1', tri_two, tri_one]; ring) hl hh
      have h6' : ∀ n', (m - 1) * (m + 1) + m + a1 + 5 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + m + a1 + 5 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m 1 a1 2 _ n' (by omega)
          (by rw [hta1', tri_one, tri_two]; ring) hl hh
      have h7 : ∀ n', (m - 1) * (m + 1) + 2 * m + a1 + 2 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + 2 * m + a1 + 2 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m 2 0 a1 _ n' (by omega)
          (by rw [hta1', tri_two, tri_zero]; ring) hl hh
      have h8 : ∀ n', (m - 1) * (m + 1) + 2 * m + a1 + 3 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + 2 * m + a1 + 3 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m 2 1 a1 _ n' (by omega)
          (by rw [hta1', tri_two, tri_one]; ring) hl hh
      have h9 : ∀ n', (m - 1) * (m + 1) + 2 * m + a1 + 4 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + 2 * m + a1 + 4 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m 1 2 a1 _ n' (by omega)
          (by rw [hta1', tri_one, tri_two]; ring) hl hh
      have hA := stitch_intervals (stitch_intervals h1 h2 (by omega) (by omega)) h3 (by omega) (by omega)
      have hB := stitch_intervals (stitch_intervals h4 h5 (by omega) (by omega)) h6' (by omega) (by omega)
      have hC := stitch_intervals (stitch_intervals h7 h8 (by omega) (by omega)) h9 (by omega) (by omega)
      have hABC := stitch_intervals (stitch_intervals hA hB (by omega) (by omega)) hC (by omega) (by omega)
      have hBmin_e : Bmin m a1 2 0 = (m - 1) * (m + 1) + a1 + 3 := by
        unfold Bmin; rw [hQ1, tri_two, tri_zero]; ring
      have hBmax_e : Bmax m a1 2 0 = (m - 1) * (m + 1) + 2 * m + a1 + 4 := by
        unfold Bmax; rw [hQ1, tri_two, hta1']
        have ha0 : a1 ≠ 0 := by intro h0; subst h0; simp [tri_zero] at hta1'; omega
        simp [zCount, ha0]; ring
      intro n' hl hh; exact hABC n' (by omega) (by omega)
    · subst hb2 hc2'
      have hta1' : tri a1 = m - 1 := by simp [tri_two] at hQ1; omega
      have h1 : ∀ n', (m - 1) * (m + 1) + a1 + 7 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + a1 + 7 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m a1 2 2 _ n' (by omega)
          (by rw [hta1', tri_two]; omega) hl hh
      have h2 : ∀ n', (m - 1) * (m + 1) + m + a1 + 5 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + m + a1 + 5 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m 2 a1 2 _ n' (by omega)
          (by rw [hta1', tri_two]; omega) hl hh
      have h3 : ∀ n', (m - 1) * (m + 1) + 2 * m + a1 + 3 ≤ n' →
          n' ≤ (m - 1) * (m + 1) + 2 * m + a1 + 3 + (m - 3) → Conjecture4At m n' :=
        fun n' hl hh => covers_tri_window_ml m 2 2 a1 _ n' (by omega)
          (by rw [hta1', tri_two]; omega) hl hh
      have h123 := stitch_intervals (stitch_intervals h1 h2 (by omega) (by omega)) h3 (by omega) (by omega)
      have hBmin_e : Bmin m a1 2 2 = (m - 1) * (m + 1) + a1 + 7 := by
        unfold Bmin; rw [hQ1, tri_two]; ring
      have hBmax_e : Bmax m a1 2 2 = (m - 1) * (m + 1) + 2 * m + a1 + 3 := by
        unfold Bmax; rw [hQ1, tri_two, hta1']
        have hz0 : zCount a1 2 2 = 0 := by
          have ha0 : a1 ≠ 0 := by intro h0; subst h0; simp [tri_zero] at hta1'; omega
          simp [zCount, ha0]
        rw [hz0]; omega
      intro n' hl hh; exact h123 n' (by omega) (by omega)

/-- **Phase 5 Extended Bound for `conjecture4`**:
`OeisA160324.conjecture4` holds unconditionally for ALL `m > 2` and ALL `n ≤ m * (m + 3)`. -/
theorem conjecture4_beyond_quadratic_v4 (m n : ℕ) (hm : 2 < m) (hn : n ≤ m * (m + 3)) :
    Conjecture4At m n := by
  by_cases hbase : n ≤ m * (m + 2)
  · exact conjecture4_beyond_quadratic m n hm hbase
  by_cases hm3 : m = 3
  · subst hm3; exact conjecture4_m3_le_40 n (by omega)
  by_cases hm4 : m = 4
  · subst hm4; exact conjecture4_m4_le_40 n (by omega)
  by_cases hm5 : m = 5
  · subst hm5; interval_cases n
    · exact ⟨0, 4, 0, 2, by omega, by decide⟩
    · exact ⟨0, 4, 1, 2, by omega, by decide⟩
    · exact ⟨1, 4, 1, 2, by omega, by decide⟩
    · exact ⟨0, 3, 3, 0, by omega, by decide⟩
    · exact ⟨0, 0, 4, 0, by omega, by decide⟩
  by_cases hm6 : m = 6
  · subst hm6; interval_cases n
    · exact ⟨0, 0, 4, 3, by omega, by decide⟩
    · exact ⟨0, 1, 4, 3, by omega, by decide⟩
    · exact ⟨0, 4, 2, 2, by omega, by decide⟩
    · exact ⟨0, 4, 2, 3, by omega, by decide⟩
    · exact ⟨1, 4, 2, 3, by omega, by decide⟩
    · exact ⟨0, 2, 4, 0, by omega, by decide⟩
  by_cases hm7 : m = 7
  · subst hm7; interval_cases n
    · exact ⟨0, 2, 4, 3, by omega, by decide⟩
    · exact ⟨0, 2, 4, 4, by omega, by decide⟩
    · exact ⟨1, 2, 4, 4, by omega, by decide⟩
    · exact ⟨2, 4, 2, 3, by omega, by decide⟩
    · exact ⟨2, 4, 2, 4, by omega, by decide⟩
    · exact ⟨2, 2, 4, 0, by omega, by decide⟩
    · exact ⟨2, 2, 4, 1, by omega, by decide⟩
  have hm8 : 8 ≤ m := by omega
  obtain ⟨a1, b1, c1, hcan1, hQ1', hns1⟩ := gauss_eureka_nonskew (m + 1) (by omega)
  obtain ⟨a2, b2, c2, hcan2, hQ2', hns2⟩ := gauss_eureka_nonskew (m + 2) (by omega)
  obtain ⟨a3, b3, c3, hcan3, hQ3', hns3⟩ := gauss_eureka_nonskew (m + 3) (by omega)
  have hQ1 : tri a1 + tri b1 + tri c1 = m + 1 := hQ1'.symm
  have hQ2 : tri a2 + tri b2 + tri c2 = m + 2 := hQ2'.symm
  have hQ3 : tri a3 + tri b3 + tri c3 = m + 3 := hQ3'.symm
  have hBmax1_ge : m * (m + 1) ≤ Bmax m a1 b1 c1 + (m - 3) := by
    unfold Bmax; rw [hQ1]
    have hta : tri c1 ≤ tri a1 := tri_mono_ml (le_trans hcan1.2.1 hcan1.1)
    have ha2 : 2 ≤ a1 := by
      have := hcan1.2.2.1; by_contra hlt; push Not at hlt
      have ha0 : a1 = 0 := by omega
      have hb0 : b1 = 0 := by have := hcan1.1; omega
      have hc0 : c1 = 0 := by have := hcan1.2.1; omega
      rw [ha0, hb0, hc0, tri_zero] at hQ1; omega
    have hmul : (m - 1) * (m + 1) + (m + 1) = m * (m + 1) := by
      have : m - 1 + 1 = m := by omega
      calc (m - 1) * (m + 1) + (m + 1) = (m - 1 + 1) * (m + 1) := by ring
        _ = m * (m + 1) := by rw [this]
    omega
  have hov12 := eureka_step_overlap m a1 b1 c1 a2 b2 c2 (by omega) hcan1 hcan2 (by omega) (by omega)
  have hov23 := eureka_step_overlap m a2 b2 c2 a3 b3 c3 (by omega) hcan2 hcan3 (by omega) (by omega)
  have hlayer1 := canonical_covers_m_add_one m a1 b1 c1 hm8 hcan1 hns1 hQ1
  have hBmin1_le : Bmin m a1 b1 c1 ≤ m * (m + 2) + 1 := by
    have hta1 : tri c1 ≤ tri b1 ∧ tri b1 ≤ tri a1 := ⟨tri_mono_ml hcan1.2.1, tri_mono_ml hcan1.1⟩
    have hS1_le : a1 + b1 + c1 ≤ m + 1 := by
      have hta_le : ∀ x : ℕ, x ≠ 1 → x ≠ 2 → x ≤ tri x := by
        intro x hx1 hx2
        match x with
        | 0 => simp
        | 1 => contradiction
        | 2 => contradiction
        | l + 3 =>
          have h2 : 2 * tri (l + 3) = (l + 3) * (l + 2) := by
            simpa [Nat.add_sub_cancel] using two_mul_tri (l + 3)
          have hmul : 2 * (l + 3) ≤ (l + 3) * (l + 2) := by
            calc 2 * (l + 3) = (l + 3) * 2 := Nat.mul_comm _ _
              _ ≤ (l + 3) * (l + 2) := Nat.mul_le_mul_left _ (by omega)
          omega
      have hta4_lem : ∀ x : ℕ, 4 ≤ x → x + 2 ≤ tri x := by
        intro x hx
        have h2 : 2 * tri x = x * (x - 1) := two_mul_tri x
        have hmul : 2 * (x + 2) ≤ x * (x - 1) := by
          have hx3 : x = (x - 4) + 4 := by omega
          have hx4 : x - 1 = (x - 4) + 3 := by omega
          rw [hx4, hx3]; nlinarith only []
        omega
      by_cases hc2' : c1 = 2
      · by_cases hb2' : b1 = 2
        · have ha4 : 4 ≤ a1 := by
            by_contra hlt; push Not at hlt
            have := tri_mono_ml (show a1 ≤ 3 by omega)
            simp only [tri_three, hb2', hc2', tri_two] at hQ1 this; omega
          have hta4 := hta4_lem a1 ha4
          have htc : tri c1 = 1 := by rw [hc2', tri_two]
          have htb : tri b1 = 1 := by rw [hb2', tri_two]
          omega
        · have hb_le : b1 ≤ tri b1 := hta_le b1 hcan1.2.2.2.1 hb2'
          have ha4 : 4 ≤ a1 := by
            by_contra hlt; push Not at hlt
            have htb3 := tri_mono_ml (show b1 ≤ 3 by have := hcan1.1; omega)
            have hta3 := tri_mono_ml (show a1 ≤ 3 by omega)
            simp only [tri_three, hc2', tri_two] at hQ1 htb3 hta3; omega
          have hta4 := hta4_lem a1 ha4
          have htc : tri c1 = 1 := by rw [hc2', tri_two]
          omega
      · by_cases hb2' : b1 = 2
        · have hc0 : c1 = 0 := by have := hcan1.2.1; have := hcan1.2.2.2.2; omega
          have ha5 : 5 ≤ a1 := by
            by_contra hlt; push Not at hlt
            have := tri_mono_ml (show a1 ≤ 4 by omega)
            have ht4 : tri 4 = 6 := by decide
            simp only [ht4, hb2', hc0, tri_two, tri_zero] at hQ1 this; omega
          have hta5 := hta4_lem a1 (by omega)
          have htb : tri b1 = 1 := by rw [hb2', tri_two]
          have htc : tri c1 = 0 := by rw [hc0, tri_zero]
          omega
        · have hb_le : b1 ≤ tri b1 := hta_le b1 hcan1.2.2.2.1 hb2'
          have hc_le : c1 ≤ tri c1 := hta_le c1 hcan1.2.2.2.2 hc2'
          have ha2' : a1 ≠ 2 := by
            intro ha2e; have := tri_mono_ml (show a1 ≤ 2 by omega)
            rw [tri_two] at this; omega
          have ha_le : a1 ≤ tri a1 := hta_le a1 hcan1.2.2.1 ha2'
          omega
    unfold Bmin; rw [hQ1]
    have hbc_le : tri b1 + 2 * tri c1 ≤ m + 1 := by omega
    have hprod_le : (m - 1) * (m + 1) + (m + 1) + (m + 1) = m * (m + 2) + 1 := by
      have hm1 : m - 1 + 1 = m := by omega
      have h1 : (m - 1) * (m + 1) + (m + 1) = m * (m + 1) := by
        calc (m - 1) * (m + 1) + (m + 1) = (m - 1 + 1) * (m + 1) := by ring
          _ = m * (m + 1) := by rw [hm1]
      rw [h1]; ring
    omega
  by_cases hb1 : n ≤ Bmax m a1 b1 c1 + (m - 3)
  · exact hlayer1 n (by omega) hb1
  · by_cases hc2 : n ≤ Bmax m a2 b2 c2 + (m - 3)
    · exact canonical_covers_m_add_two_ext m a2 b2 c2 hm8 hcan2 hns2 hQ2 n (by omega) (le_min hc2 hn)
    · have hBmax3_ge : m * (m + 3) ≤ Bmax m a3 b3 c3 + (m - 3) := by
        unfold Bmax; rw [hQ3]
        have hta : tri c3 ≤ tri a3 := tri_mono_ml (le_trans hcan3.2.1 hcan3.1)
        have ha2 : 2 ≤ a3 := by
          have := hcan3.2.2.1; by_contra hlt; push Not at hlt
          have ha0 : a3 = 0 := by omega
          have hb0 : b3 = 0 := by have := hcan3.1; omega
          have hc0 : c3 = 0 := by have := hcan3.2.1; omega
          rw [ha0, hb0, hc0, tri_zero] at hQ3; omega
        have hmul : (m - 1) * (m + 3) + (m + 3) = m * (m + 3) := by
          have : m - 1 + 1 = m := by omega
          calc (m - 1) * (m + 3) + (m + 3) = (m - 1 + 1) * (m + 3) := by ring
            _ = m * (m + 3) := by rw [this]
        omega
      exact canonical_covers_m_add_three m a3 b3 c3 hm8 hcan3 hns3 hQ3 n (by omega) (le_min (le_trans hn hBmax3_ge) hn)

/-! ### Part B: Sharpened `conjecture2` Cubic (`n ≤ m^3`) & Degree-Doubling Tower (`4*m*(m/8)^(2^t)`) -/

private lemma conjecture2At_of_windowFree_ml {m a b n : ℕ} (h : Conjecture2WindowFree m a b n) :
    Conjecture2At m n := by
  rcases h with ⟨x, _, hn⟩
  exact ⟨x, hn⟩

private lemma conjecture2WindowFree_of_slack_ml (m t n : ℕ) (hmt : 3 + t ≤ m)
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
      rw [Finset.sum_range_add]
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

/-- **Sharpened Unconditional Cubic Theorem (`n ≤ m^3`) for `OeisA160324.conjecture2`**:
For all `m ≥ 14` and all `n ≤ m ^ 3`, `Conjecture2At m n` holds unconditionally
(4× stronger than Phase 3's `m ^ 3 / 4`). -/
theorem conjecture2_cubic_sharpened (m n : ℕ) (hm : 14 ≤ m) (hn : n ≤ m ^ 3) :
    Conjecture2At m n := by
  by_cases hm40 : 40 ≤ m
  · refine conjecture2_quintic m n hm40 (le_trans hn ?_)
    have hm2 : 32 ≤ m ^ 2 := by nlinarith
    have hmul : 32 * m ^ 3 ≤ m ^ 5 := by
      calc 32 * m ^ 3 ≤ m ^ 2 * m ^ 3 := Nat.mul_le_mul_right _ hm2
        _ = m ^ 5 := by ring
    omega
  · let L : ℕ := 3 * m
    let U0 : ℕ := (m - 1) * (m - 4)
    by_cases hlow : n ≤ L
    · exact conjecture2_quadratic m n (by omega) (le_trans hlow (by dsimp only [L]; nlinarith))
    have hcov0 : ∀ n', L ≤ n' → n' ≤ U0 → Conjecture2WindowFree m 3 5 n' := fun n' h1 h2 =>
      conjecture2WindowFree_of_slack_ml m 2 n' (by omega) (conjecture4_slack2_interval m n' (by omega) h1 h2)
    have hLU0 : L ≤ U0 := by
      have hcast : ((L : ℕ) : ℤ) ≤ ((U0 : ℕ) : ℤ) := by
        dsimp only [L, U0]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]
        push_cast; nlinarith [show (14 : ℤ) ≤ m by omega]
      exact_mod_cast hcast
    by_cases hm14 : m = 14
    · subst hm14
      have hcov1 := conjecture2_buffer_extend 14 3 5 42 130 6 (by omega) (by omega) (by omega)
        (by omega) (by decide) hcov0
      have hcov2 := conjecture2_buffer_extend 14 4 5 42 (polygonalNumber 18 6 + 130) 20
        (by omega) (by omega) (by omega) (by decide) (by decide) hcov1
      exact conjecture2At_of_windowFree_ml (hcov2 n (by omega) (le_trans hn (by decide)))
    by_cases hm15 : m = 15
    · subst hm15
      have hcov1 := conjecture2_buffer_extend 15 3 5 45 154 7 (by omega) (by omega) (by omega)
        (by omega) (by decide) hcov0
      have hcov2 := conjecture2_buffer_extend 15 4 5 45 (polygonalNumber 19 7 + 154) 27
        (by omega) (by omega) (by omega) (by decide) (by decide) hcov1
      exact conjecture2At_of_windowFree_ml (hcov2 n (by omega) (le_trans hn (by decide)))
    have hm16 : 16 ≤ m := by omega
    let X1 : ℕ := m - 9
    let X2 : ℕ := 2 * m - 10
    have hstep1 : (m + 3 - 1) * (X1 - 1) + 1 ≤ U0 - L := by
      have hz : (((m + 3 - 1) * (X1 - 1) + 1 : ℕ) : ℤ) ≤ ((U0 - L : ℕ) : ℤ) := by
        rw [Nat.cast_sub hLU0]
        dsimp only [U0, L, X1]
        have h1 : m + 3 - 1 = m + 2 := by omega
        have h2 : m - 9 - 1 = m - 10 := by omega
        rw [h1, h2]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 10 ≤ m),
          Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]
        push_cast
        nlinarith [show (16 : ℤ) ≤ m by omega]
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
        push_cast at hc; linarith
      have hU0z : (U0 : ℤ) = ((m : ℤ) - 1) * ((m : ℤ) - 4) := by
        dsimp only [U0]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 4 ≤ m)]; push_cast; ring
      have hU1z : (U1 : ℤ) = (polygonalNumber (m + 4) X1 : ℤ) + (U0 : ℤ) := by dsimp only [U1]; push_cast; rfl
      have hLz : (L : ℤ) = 3 * (m : ℤ) := by dsimp only [L]; push_cast; ring
      linarith
    have hLU1 : L ≤ U1 := by
      have hm_z : (16 : ℤ) ≤ m := by omega
      have hpos : 0 ≤ (m : ℤ) ^ 2 * ((m : ℤ) - 15) + 38 * (m : ℤ) + 170 := by nlinarith
      have hpos2 : 0 ≤ (m : ℤ) ^ 3 - 15 * (m : ℤ) ^ 2 + 38 * (m : ℤ) + 170 := by linarith
      exact_mod_cast (by linarith : (L : ℤ) ≤ (U1 : ℤ))
    have hstep2 : (m + 4 - 1) * (X2 - 1) + 1 ≤ U1 - L := by
      have hz : 2 * (((m + 4 - 1) * (X2 - 1) + 1 : ℕ) : ℤ) ≤ 2 * ((U1 - L : ℕ) : ℤ) := by
        rw [Nat.cast_sub hLU1]
        have h1 : m + 4 - 1 = m + 3 := by omega
        have h2 : X2 - 1 = 2 * m - 11 := by omega
        rw [h1, h2]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 11 ≤ 2 * m)]
        push_cast
        have hm_z : (16 : ℤ) ≤ m := by omega
        have hdiff : ((m : ℤ) ^ 3 - 15 * (m : ℤ) ^ 2 + 38 * (m : ℤ) + 170) -
            2 * (((m : ℤ) + 3) * (2 * (m : ℤ) - 11) + 1) =
            (m : ℤ) * ((m : ℤ) - 16) * ((m : ℤ) - 3) + 234 := by ring
        have hpos : 0 ≤ (m : ℤ) * ((m : ℤ) - 16) * ((m : ℤ) - 3) + 234 := by nlinarith
        linarith
      exact_mod_cast (by linarith : (((m + 4 - 1) * (X2 - 1) + 1 : ℕ) : ℤ) ≤ ((U1 - L : ℕ) : ℤ))
    let U2 : ℕ := polygonalNumber (m + 5) X2 + U1
    have hU2_ge : m ^ 3 ≤ U2 := by
      have hp2 : 2 * polygonalNumber (m + 5) X2 = (m + 3) * (X2 * (X2 - 1)) + 2 * X2 := by
        have h2t : 2 * tri X2 = X2 * (X2 - 1) := two_mul_tri X2
        rw [polygonalNumber_eq_tri, show m + 5 - 2 = m + 3 by omega]
        calc 2 * ((m + 3) * tri X2 + X2)
            = (m + 3) * (2 * tri X2) + 2 * X2 := by ring
          _ = (m + 3) * (X2 * (X2 - 1)) + 2 * X2 := by rw [h2t]
      have hz : 2 * (m : ℤ) ^ 3 ≤ 2 * (U2 : ℤ) := by
        have hc : ((2 * polygonalNumber (m + 5) X2 : ℕ) : ℤ) =
            (((m + 3) * (X2 * (X2 - 1)) + 2 * X2 : ℕ) : ℤ) := by exact_mod_cast hp2
        rw [show X2 - 1 = 2 * m - 11 by omega] at hc
        dsimp only [X2] at hc
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 10 ≤ 2 * m),
          Nat.cast_sub (by omega : 11 ≤ 2 * m)] at hc
        push_cast at hc
        have hm_z : (16 : ℤ) ≤ m := by omega
        have hdiff : ((m : ℤ) + 3) * ((2 * (m : ℤ) - 10) * (2 * (m : ℤ) - 11)) - 2 * (m : ℤ) ^ 3 =
            2 * (m : ℤ) ^ 2 * ((m : ℤ) - 16) + 2 * (m : ℤ) * ((m : ℤ) - 16) + 16 * (m : ℤ) + 330 := by ring
        have hpos : 0 ≤ ((m : ℤ) + 3) * ((2 * (m : ℤ) - 10) * (2 * (m : ℤ) - 11)) - 2 * (m : ℤ) ^ 3 := by
          nlinarith
        have hU2z : (polygonalNumber (m + 5) X2 : ℤ) ≤ (U2 : ℤ) := by
          dsimp only [U2]; rw [Nat.cast_add]; linarith [Int.natCast_nonneg U1]
        linarith
      exact_mod_cast (by linarith : (m : ℤ) ^ 3 ≤ (U2 : ℤ))
    have hcov2 := conjecture2_buffer_extend m 4 5 L U1 X2 (by omega) (by omega) (by omega) hLU1 hstep2 hcov1
    exact conjecture2At_of_windowFree_ml (hcov2 n (by omega) (le_trans hn hU2_ge))

/- Local helper for `conjecture2_degree_tower_sharpened` (using public `eureka_step_overlap_general`) -/

private lemma covers_slack_tri_ml (m t x1 x2 x3 v n : ℕ) (hm : 1 ≤ m)
    (hv : (m - 1) * (tri x1 + tri x2 + tri x3) + (tri x2 + 2 * tri x3) + (x1 + x2 + x3) = v)
    (hlo : v ≤ n) (hhi : n ≤ v + (m - 3 - t)) :
    Conjecture4SlackAt m t n := by
  have heq : polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 = v := by
    rw [three_polygonal_decomp m x1 x2 x3 hm, hv]
  exact ⟨x1, x2, x3, n - v, by omega, by rw [heq]; omega⟩

private lemma stitch_slack_ml {m t lo mid1 mid2 hi : ℕ}
    (h1 : ∀ n, lo ≤ n → n ≤ mid1 + (m - 3 - t) → Conjecture4SlackAt m t n)
    (h2 : ∀ n, mid2 ≤ n → n ≤ hi + (m - 3 - t) → Conjecture4SlackAt m t n)
    (hstep : mid2 ≤ mid1 + (m - 2 - t)) (hmt : 3 + t ≤ m) :
    ∀ n, lo ≤ n → n ≤ hi + (m - 3 - t) → Conjecture4SlackAt m t n := by
  intro n hlo hhi
  by_cases hn : n ≤ mid1 + (m - 3 - t)
  · exact h1 n hlo hn
  · exact h2 n (by omega) hhi

private lemma perm_slack_zero_flips_ml (m t c b a : ℕ) (hmt : 4 + t ≤ m) :
    ∀ n,
      (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a) ≤ n →
      n ≤ (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a) + zCount a b c + (m - 3 - t) →
      Conjecture4SlackAt m t n := by
  let base := (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a)
  let bump (k : ℕ) : ℕ := if k = 0 then 1 else k
  have htri_bump : ∀ k : ℕ, tri (bump k) = tri k := fun k => by by_cases hk : k = 0 <;> simp [bump, hk, tri]
  have hval_bump : ∀ k : ℕ, bump k = k + (if k = 0 then 1 else 0) := fun k => by by_cases hk : k = 0 <;> simp [bump, hk]
  have h0 : ∀ n, base ≤ n → n ≤ base + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri_ml m t c b a base n (by omega) rfl hlo hhi
  have h1 : ∀ n, base + (if c = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri_ml m t (bump c) b a (base + (if c = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, hval_bump c]; dsimp only [base]; omega) hlo hhi
  have h2 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri_ml m t (bump c) (bump b) a
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, htri_bump b, hval_bump c, hval_bump b]; dsimp only [base]; omega) hlo hhi
  have h3 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) + (m - 3 - t) →
      Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri_ml m t (bump c) (bump b) (bump a)
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, htri_bump b, htri_bump a, hval_bump c, hval_bump b, hval_bump a]; dsimp only [base]; omega) hlo hhi
  have h01 := stitch_slack_ml h0 h1 (by split_ifs <;> omega) (by omega)
  have h02 := stitch_slack_ml h01 h2 (by split_ifs <;> omega) (by omega)
  have h03 := stitch_slack_ml h02 h3 (by split_ifs <;> omega) (by omega)
  intro n hlo hhi
  have hzc : zCount a b c =
      (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) := by
    unfold zCount; omega
  exact h03 n hlo (by omega)

private lemma canonical_covers_slack_of_spread_le_ml (m t a b c : ℕ) (hmt : 4 + t ≤ m)
    (hcan : Canonical a b c) (hspread : tri a - tri c ≤ m - 2 - t) :
    ∀ n, Bmin m a b c ≤ n → n ≤ Bmax m a b c + (m - 3 - t) → Conjecture4SlackAt m t n := by
  have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono_ml hcan.2.1, tri_mono_ml hcan.1⟩
  let Q := tri a + tri b + tri c
  let S := a + b + c
  have h_abc : ∀ n, (m - 1) * Q + (tri b + 2 * tri c) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri c) + S + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri_ml m t a b c _ n (by omega) rfl hlo hhi
  have h_acb : ∀ n, (m - 1) * Q + (tri c + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri c + 2 * tri b) + S + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri_ml m t a c b _ n (by omega) (by
      have h1 : tri a + tri c + tri b = Q := by omega
      have h2 : a + c + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cab : ∀ n, (m - 1) * Q + (tri a + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri a + 2 * tri b) + S + (m - 3 - t) → Conjecture4SlackAt m t n :=
    fun n hlo hhi => covers_slack_tri_ml m t c a b _ n (by omega) (by
      have h1 : tri c + tri a + tri b = Q := by omega
      have h2 : c + a + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cba : ∀ n, (m - 1) * Q + (tri b + 2 * tri a) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri a) + S + zCount a b c + (m - 3 - t) → Conjecture4SlackAt m t n := by
    intro n hlo hhi
    have h1 : tri c + tri b + tri a = Q := by omega
    have h2 : c + b + a = S := by omega
    exact perm_slack_zero_flips_ml m t c b a hmt n (by rw [h1, h2]; exact hlo) (by rw [h1, h2]; exact hhi)
  have h12 := stitch_slack_ml h_abc h_acb (by omega) (by omega)
  have h13 := stitch_slack_ml h12 h_cab (by omega) (by omega)
  have h14 := stitch_slack_ml h13 h_cba (by omega) (by omega)
  intro n hlo hhi
  exact h14 n (by simpa [Bmin, Q, S] using hlo) (by simpa [Bmax, Q, S] using hhi)

private lemma conjecture4_slack_general_interval_ml (t m : ℕ)
    (hm : max 128 (16 * (4 * t + 10) ^ 2) ≤ m) :
    ∃ L_t : ℕ, L_t ≤ m ^ 2 / 4 ∧
      ∀ n', L_t ≤ n' → n' ≤ (m - 1) * (m - 2 - t) → Conjecture4SlackAt m t n' := by
  have hm128 : 128 ≤ m := le_trans (le_max_left _ _) hm
  have hm_t : 16 * (4 * t + 10) ^ 2 ≤ m := le_trans (le_max_right _ _) hm
  have hsq_lin : 160 * (4 * t + 10) ≤ m := by nlinarith
  have hmt : 4 + t ≤ m := by nlinarith
  let Q0 : ℕ := 3 * tri (4 * t + 9) + 1
  have hQ0_ub : 2 * Q0 ≤ 3 * (4 * t + 10) ^ 2 := by
    have h2t : 2 * tri (4 * t + 9) = (4 * t + 9) * (4 * t + 8) := by
      have h := two_mul_tri (4 * t + 9); rwa [show 4 * t + 9 - 1 = 4 * t + 8 by omega] at h
    have hz : 2 * (Q0 : ℤ) ≤ 3 * (4 * (t : ℤ) + 10) ^ 2 := by
      have hc : (2 * (tri (4 * t + 9) : ℤ)) = (4 * (t : ℤ) + 9) * (4 * (t : ℤ) + 8) := by exact_mod_cast h2t
      dsimp only [Q0]; push_cast; linarith
    exact_mod_cast hz
  have hQ0_le_hi : Q0 ≤ m - 2 - t := by omega
  obtain ⟨a0, b0, c0, hcan0, hQ0_eq⟩ := gauss_eureka_canonical Q0
  let L_t : ℕ := Bmin m a0 b0 c0
  have hLt_le : L_t ≤ m ^ 2 / 4 := by
    have hle_tri : ∀ x : ℕ, x ≠ 1 → x ≤ 2 * tri x := by
      intro x hx
      match x with
      | 0 => simp
      | 1 => contradiction
      | j + 2 =>
        have h2 : 2 * tri (j + 2) = (j + 2) * (j + 1) := by
          simpa [Nat.add_sub_cancel] using two_mul_tri (j + 2)
        have h3 : j + 2 ≤ (j + 2) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    have hS0 : a0 + b0 + c0 ≤ 3 * Q0 := by
      have h1 := hle_tri a0 hcan0.2.2.1; have h2 := hle_tri b0 hcan0.2.2.2.1; have h3 := hle_tri c0 hcan0.2.2.2.2
      omega
    have hbm : L_t ≤ (m + 4) * Q0 := by
      have hsum : tri a0 + tri b0 + tri c0 = Q0 := hQ0_eq.symm
      have hsub : tri b0 + 2 * tri c0 ≤ 2 * Q0 := by have := tri_mono_ml hcan0.2.1; omega
      have hdist : (m + 4) * Q0 = (m - 1) * Q0 + 5 * Q0 := by
        rw [show m + 4 = (m - 1) + 5 by omega, add_mul]
      have hB : L_t = (m - 1) * Q0 + (tri b0 + 2 * tri c0) + (a0 + b0 + c0) := by
        unfold L_t Bmin; rw [hsum]
      rw [hB, hdist]; omega
    have hm_bound : 4 * ((m + 4) * Q0) ≤ m ^ 2 := by
      have h1 : 4 * (m + 4) ≤ 5 * m := by omega
      have h4 : 5 * Q0 ≤ m := by omega
      have h5 : (5 * m) * Q0 ≤ m * m := by have := Nat.mul_le_mul_right m h4; linarith
      have h6 : 4 * ((m + 4) * Q0) ≤ (5 * m) * Q0 := by have := Nat.mul_le_mul_right Q0 h1; linarith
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
      refine ⟨a0, b0, c0, hcan0, by omega, fun n' hlo' hhi' =>
        canonical_covers_slack_of_spread_le_ml m t a0 b0 c0 hmt hcan0 (by omega) n' hlo' hhi'⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b, c, hcan, hQ, hcov⟩ := ih (by omega)
      obtain ⟨a', b', c', hcan', hQ'⟩ := gauss_eureka_canonical (Q0 + (k + 1))
      have hQ'' : tri a' + tri b' + tri c' = Q0 + (k + 1) := hQ'.symm
      refine ⟨a', b', c', hcan', hQ'', fun n' hlo' hhi' => ?_⟩
      have hov := eureka_step_overlap_general m t a b c a' b' c' (by omega) hcan hcan' (by omega) (by omega)
      by_cases hprev : n' ≤ Bmax m a b c + (m - 3 - t)
      · exact hcov n' hlo' hprev
      · exact canonical_covers_slack_of_spread_le_ml m t a' b' c' hmt hcan' (by omega) n' (by omega) hhi'
  obtain ⟨a, b, c, _, hQ, hcov⟩ := hcov_all (m - 2 - t - Q0) (by omega)
  refine ⟨L_t, hLt_le, fun n' hlo' hhi' => hcov n' hlo' ?_⟩
  have hQ_eq : tri a + tri b + tri c = m - 2 - t := by omega
  have hBmax_ge : (m - 1) * (m - 2 - t) ≤ Bmax m a b c + (m - 3 - t) := by
    unfold Bmax; rw [hQ_eq]; omega
  exact le_trans hhi' hBmax_ge

/-- **Sharpened Super-Polynomial Degree-Doubling Tower (`4 * m * (m / 8) ^ (2 ^ t)`) for `conjecture2`**:
Replacing `v3.1`'s `2m` step factor with `9m / 8` sharpens the base from `m / 64` to `m / 8`
(an `8 ^ (2 ^ t - 1)×` gain at every level `t ≥ 1`). -/
theorem conjecture2_degree_tower_sharpened (t m n : ℕ)
    (hm : max 128 (16 * (4 * t + 10) ^ 2) ≤ m)
    (hn : n ≤ 4 * m * (m / 8) ^ (2 ^ t)) :
    Conjecture2At m n := by
  have hm128 : 128 ≤ m := le_trans (le_max_left _ _) hm
  have hm_t : 16 * (4 * t + 10) ^ 2 ≤ m := le_trans (le_max_right _ _) hm
  have ht_lin : 160 * (4 * t + 10) ≤ m := by nlinarith
  obtain ⟨L_t, hLt_le, hbase_cov⟩ := conjecture4_slack_general_interval_ml t m hm
  by_cases hlow : n ≤ L_t
  · have h2le3 : m ^ 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact conjecture2_cubic m n (by omega) (le_trans hlow (le_trans hLt_le (Nat.div_le_div_right h2le3)))
  · have htower : ∀ j ≤ t,
        ∃ U : ℕ,
          L_t + 4 * m * (m / 8) ^ (2 ^ j) ≤ U ∧
          ∀ n', L_t ≤ n' → n' ≤ U → Conjecture2WindowFree m (3 + j) (3 + t) n' := by
      intro j
      induction j with
      | zero =>
        intro _
        let U0 := (m - 1) * (m - 2 - t)
        have hU0_ge : 3 * m ^ 2 / 4 ≤ U0 := by
          have hz : 3 * (m : ℤ) ^ 2 ≤ 4 * (U0 : ℤ) := by
            have hm_sub : m - 2 - t = m - (2 + t) := by omega
            dsimp only [U0]; rw [hm_sub]
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 + t ≤ m)]
            push_cast
            have ht_z : 160 * (4 * (t : ℤ) + 10) ≤ m := by exact_mod_cast ht_lin
            nlinarith
          have hnat : 3 * m ^ 2 ≤ 4 * U0 := by exact_mod_cast hz
          omega
        have hdiv : 8 * (m / 8) ≤ m := Nat.mul_div_le m 8
        have hinv : 4 * m * (m / 8) ≤ m ^ 2 / 2 := by
          have h1 : 2 * (4 * m * (m / 8)) ≤ m ^ 2 := by
            have := Nat.mul_le_mul_left m hdiv
            have hsq : m ^ 2 = m * m := by ring
            linarith
          omega
        have hLU_base : L_t + 4 * m * (m / 8) ^ (2 ^ 0) ≤ U0 := by
          simp only [pow_zero, pow_one]; omega
        refine ⟨U0, hLU_base, fun n' h1 h2 =>
          conjecture2WindowFree_of_slack_ml m t n' (by omega) (hbase_cov n' h1 h2)⟩
      | succ j ih =>
        intro hj
        obtain ⟨U, hU_lb, hcovU⟩ := ih (by omega)
        let A : ℕ := (m / 8) ^ (2 ^ j)
        have hA_ge16 : 16 ≤ A := by
          have h1 : 16 ≤ m / 8 := by omega
          have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
          calc 16 = 16 ^ 1 := by simp
            _ ≤ (m / 8) ^ 1 := by simpa using h1
            _ ≤ (m / 8) ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) h2
        have hgap : 4 * m * A ≤ U - L_t := by
          change L_t + 4 * m * A ≤ U at hU_lb; omega
        have hLU : L_t ≤ U := by omega
        let X : ℕ := 8 * (U - L_t) / (9 * m)
        have hX_lb : 3 * A ≤ X := by
          dsimp only [X]
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by nlinarith)
        have hX_ub : 9 * m * X ≤ 8 * (U - L_t) := Nat.mul_div_le _ _
        have hstep : (m + (3 + j) - 1) * (X - 1) + 1 ≤ U - L_t := by
          have hcoef : 8 * (m + (3 + j) - 1) ≤ 9 * m := by omega
          have hmul : 8 * ((m + (3 + j) - 1) * (X - 1)) ≤ (9 * m) * (X - 1) := by
            have := Nat.mul_le_mul_right (X - 1) hcoef; linarith
          have hX1 : 9 * m * (X - 1) + 8 ≤ 9 * m * X := by
            have hsub : 9 * m * X = 9 * m * (X - 1) + 9 * m := by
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
          have hX_pred : 3 * A ≤ X - 1 := by
            have h32 : 32 * A ≤ 9 * X + 9 := by
              have hmod := Nat.div_add_mod (8 * (U - L_t)) (9 * m)
              have hrem : (8 * (U - L_t)) % (9 * m) < 9 * m := Nat.mod_lt _ (by omega)
              have h1 : 32 * m * A ≤ 8 * (U - L_t) := by linarith
              have h2 : 8 * (U - L_t) = 9 * m * X + (8 * (U - L_t)) % (9 * m) := hmod.symm
              have h3 : 32 * m * A ≤ m * (9 * X + 9) := by nlinarith
              exact Nat.le_of_mul_le_mul_left (by linarith) (show 0 < m by omega)
            omega
          have hsq_lb : 9 * A ^ 2 ≤ X * (X - 1) := by
            have := Nat.mul_le_mul hX_lb hX_pred
            have hsq : (3 * A) * (3 * A) = 9 * A ^ 2 := by ring
            omega
          have hmul_lb : 8 * m * A ^ 2 ≤ (m + 2 + j) * (X * (X - 1)) := by
            calc 8 * m * A ^ 2 ≤ 9 * m * A ^ 2 := by nlinarith
              _ = m * (9 * A ^ 2) := by ring
              _ ≤ (m + 2 + j) * (X * (X - 1)) := Nat.mul_le_mul (by omega) hsq_lb
          have hA2 : A ^ 2 = (m / 8) ^ (2 ^ (j + 1)) := by
            dsimp only [A]; rw [← pow_mul, pow_succ]
          have hstep_lb : 4 * m * (m / 8) ^ (2 ^ (j + 1)) ≤ polygonalNumber (m + (3 + j) + 1) X := by
            rw [← hA2]
            have h2p : 8 * m * A ^ 2 ≤ 2 * polygonalNumber (m + (3 + j) + 1) X := by linarith
            have heq8 : 8 * m * A ^ 2 = 2 * (4 * m * A ^ 2) := by ring
            omega
          dsimp only [U_next]; omega
        · exact conjecture2_buffer_extend m (3 + j) (3 + t) L_t U X (by omega) (by omega) (by omega)
            hLU hstep hcovU
    obtain ⟨U_t, hUt_lb, hcov_t⟩ := htower t le_rfl
    exact conjecture2At_of_windowFree_ml (hcov_t n (by omega) (by omega))

/-! ### Part C: Generic `Mod12Mat` Rotation Engine & `conjecture1` Density `0.34733% > 0.25%` -/

/-- Compact mod-12 residue matrix for fast pure-kernel `decide` verification. -/
structure Mod12Mat where
  m11 : ℕ
  m12 : ℕ
  m13 : ℕ
  m21 : ℕ
  m22 : ℕ
  m23 : ℕ
  m31 : ℕ
  m32 : ℕ
  m33 : ℕ

def IntMat3.toMod12' (R : IntMat3) : Mod12Mat :=
  { m11 := (R.a11 % 12).toNat, m12 := (R.a12 % 12).toNat, m13 := (R.a13 % 12).toNat
    m21 := (R.a21 % 12).toNat, m22 := (R.a22 % 12).toNat, m23 := (R.a23 % 12).toNat
    m31 := (R.a31 % 12).toNat, m32 := (R.a32 % 12).toNat, m33 := (R.a33 % 12).toNat }

def Mod12Mat.hitsNat (M : Mod12Mat) (a b c : ℕ) : Bool :=
  let s := (M.m11 * a + M.m12 * b + M.m13 * c) % 12
  let t := (M.m21 * a + M.m22 * b + M.m23 * c) % 12
  let u := (M.m31 * a + M.m32 * b + M.m33 * c) % 12
  ((s + 13 - t) % 6 == 0) && ((s + t + 27 - 2 * u) % 12 == 0) && ((s + t + u) % 6 == 0)

def IntMat3.rayOk' (R : IntMat3) (r : ℤ × ℤ × ℤ) : Bool :=
  let s := R.s r.1 r.2.1 r.2.2
  let t := R.t r.1 r.2.1 r.2.2
  let u := R.u r.1 r.2.1 r.2.2
  decide (0 ≤ s - t ∧ 0 ≤ s + t - 2 * u ∧ 0 ≤ s + t + u)

def IntMat3.isOrthSimB' (R : IntMat3) (d : ℤ) : Bool :=
  decide (R.a11 ^ 2 + R.a21 ^ 2 + R.a31 ^ 2 = d ^ 2) &&
  decide (R.a12 ^ 2 + R.a22 ^ 2 + R.a32 ^ 2 = d ^ 2) &&
  decide (R.a13 ^ 2 + R.a23 ^ 2 + R.a33 ^ 2 = d ^ 2) &&
  decide (R.a11 * R.a12 + R.a21 * R.a22 + R.a31 * R.a32 = 0) &&
  decide (R.a11 * R.a13 + R.a21 * R.a23 + R.a31 * R.a33 = 0) &&
  decide (R.a12 * R.a13 + R.a22 * R.a23 + R.a32 * R.a33 = 0)

def checkValidMats' (d : ℤ) (r1 r2 r3 : ℤ × ℤ × ℤ) (L : List IntMat3) : Bool :=
  L.all fun R => R.isOrthSimB' d && R.rayOk' r1 && R.rayOk' r2 && R.rayOk' r3

def checkMod12Cover' (L : List IntMat3) : Bool :=
  let Lm := L.map IntMat3.toMod12'
  (List.range 12).all fun a =>
    (List.range 12).all fun b =>
      (List.range 12).all fun c =>
        !((a * a + b * b + c * c) % 12 == 2) || Lm.any (fun M => M.hitsNat a b c)

private lemma mod12_nat_eq' (x : ℤ) : ((x % 12).toNat : ℤ) = x % 12 :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))

private lemma mod12_lin_eq' (x1 x2 x3 s0 t0 u0 : ℤ) :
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
    rw [mod12_nat_eq', mod12_nat_eq', mod12_nat_eq', mod12_nat_eq', mod12_nat_eq', mod12_nat_eq']
  simpa [Int.add_emod, Int.mul_emod] using hcast

private lemma hitsNat_sound' (R : IntMat3) (s0 t0 u0 : ℤ)
    (h : R.toMod12'.hitsNat (s0 % 12).toNat (t0 % 12).toNat (u0 % 12).toNat = true) :
    (6 : ℤ) ∣ R.s s0 t0 u0 - R.t s0 t0 u0 + 1 ∧
    (12 : ℤ) ∣ R.s s0 t0 u0 + R.t s0 t0 u0 - 2 * R.u s0 t0 u0 + 3 ∧
    (6 : ℤ) ∣ R.s s0 t0 u0 + R.t s0 t0 u0 + R.u s0 t0 u0 := by
  set sn : ℕ := ((R.a11 % 12).toNat * (s0 % 12).toNat + (R.a12 % 12).toNat * (t0 % 12).toNat + (R.a13 % 12).toNat * (u0 % 12).toNat) % 12
  set tn : ℕ := ((R.a21 % 12).toNat * (s0 % 12).toNat + (R.a22 % 12).toNat * (t0 % 12).toNat + (R.a23 % 12).toNat * (u0 % 12).toNat) % 12
  set un : ℕ := ((R.a31 % 12).toNat * (s0 % 12).toNat + (R.a32 % 12).toNat * (t0 % 12).toNat + (R.a33 % 12).toNat * (u0 % 12).toNat) % 12
  have hsn : (sn : ℤ) = R.s s0 t0 u0 % 12 := by simpa [sn, IntMat3.s] using mod12_lin_eq' R.a11 R.a12 R.a13 s0 t0 u0
  have htn : (tn : ℤ) = R.t s0 t0 u0 % 12 := by simpa [tn, IntMat3.t] using mod12_lin_eq' R.a21 R.a22 R.a23 s0 t0 u0
  have hun : (un : ℤ) = R.u s0 t0 u0 % 12 := by simpa [un, IntMat3.u] using mod12_lin_eq' R.a31 R.a32 R.a33 s0 t0 u0
  have hsn_lt : sn < 12 := Nat.mod_lt _ (by norm_num)
  have htn_lt : tn < 12 := Nat.mod_lt _ (by norm_num)
  have hun_lt : un < 12 := Nat.mod_lt _ (by norm_num)
  simp only [Mod12Mat.hitsNat, IntMat3.toMod12', Bool.and_eq_true, beq_iff_eq] at h
  change ((sn + 13 - tn) % 6 = 0 ∧ (sn + tn + 27 - 2 * un) % 12 = 0) ∧ (sn + tn + un) % 6 = 0 at h
  omega

private lemma isOrthSim_of_B' {R : IntMat3} {d : ℤ} (h : R.isOrthSimB' d = true) :
    R.isOrthSim d := by
  simp only [IntMat3.isOrthSimB', Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma rayOk_sound' {R : IntMat3} {r : ℤ × ℤ × ℤ} (h : R.rayOk' r = true) :
    0 ≤ R.s r.1 r.2.1 r.2.2 - R.t r.1 r.2.1 r.2.2 ∧
    0 ≤ R.s r.1 r.2.1 r.2.2 + R.t r.1 r.2.1 r.2.2 - 2 * R.u r.1 r.2.1 r.2.2 ∧
    0 ≤ R.s r.1 r.2.1 r.2.2 + R.t r.1 r.2.1 r.2.2 + R.u r.1 r.2.1 r.2.2 := by
  simpa [IntMat3.rayOk'] using h

private lemma cone_nonneg_of_combo' {R : IntMat3} {c1 c2 c3 : ℤ}
    {r1 r2 r3 : ℤ × ℤ × ℤ} {s0 t0 u0 : ℤ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hs0 : s0 = c1 * r1.1 + c2 * r2.1 + c3 * r3.1)
    (ht0 : t0 = c1 * r1.2.1 + c2 * r2.2.1 + c3 * r3.2.1)
    (hu0 : u0 = c1 * r1.2.2 + c2 * r2.2.2 + c3 * r3.2.2)
    (hr1 : R.rayOk' r1 = true) (hr2 : R.rayOk' r2 = true) (hr3 : R.rayOk' r3 = true) :
    0 ≤ R.s s0 t0 u0 - R.t s0 t0 u0 + 1 ∧
    0 ≤ R.s s0 t0 u0 + R.t s0 t0 u0 - 2 * R.u s0 t0 u0 + 3 ∧
    0 ≤ R.s s0 t0 u0 + R.t s0 t0 u0 + R.u s0 t0 u0 := by
  obtain ⟨h1a, h1b, h1c⟩ := rayOk_sound' hr1
  obtain ⟨h2a, h2b, h2c⟩ := rayOk_sound' hr2
  obtain ⟨h3a, h3b, h3c⟩ := rayOk_sound' hr3
  have hs_eq : R.s s0 t0 u0 = c1 * R.s r1.1 r1.2.1 r1.2.2 + c2 * R.s r2.1 r2.2.1 r2.2.2 + c3 * R.s r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.s, hs0, ht0, hu0]; ring
  have ht_eq : R.t s0 t0 u0 = c1 * R.t r1.1 r1.2.1 r1.2.2 + c2 * R.t r2.1 r2.2.1 r2.2.2 + c3 * R.t r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.t, hs0, ht0, hu0]; ring
  have hu_eq : R.u s0 t0 u0 = c1 * R.u r1.1 r1.2.1 r1.2.2 + c2 * R.u r2.1 r2.2.1 r2.2.2 + c3 * R.u r3.1 r3.2.1 r3.2.2 := by
    simp only [IntMat3.u, hs0, ht0, hu0]; ring
  rw [hs_eq, ht_eq, hu_eq]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma exists_mat_of_cover' {L : List IntMat3} (hcov : checkMod12Cover' L = true)
    {s0 t0 u0 : ℤ} (hmod : (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 = 2) :
    ∃ R ∈ L, R.toMod12'.hitsNat (s0 % 12).toNat (t0 % 12).toNat (u0 % 12).toNat = true := by
  let a := (s0 % 12).toNat
  let b := (t0 % 12).toNat
  let c := (u0 % 12).toNat
  have ha_lt : a < 12 := by have := Int.emod_lt_of_pos s0 (by norm_num : (0 : ℤ) < 12); have := Int.emod_nonneg s0 (by norm_num : (12 : ℤ) ≠ 0); omega
  have hb_lt : b < 12 := by have := Int.emod_lt_of_pos t0 (by norm_num : (0 : ℤ) < 12); have := Int.emod_nonneg t0 (by norm_num : (12 : ℤ) ≠ 0); omega
  have hc_lt : c < 12 := by have := Int.emod_lt_of_pos u0 (by norm_num : (0 : ℤ) < 12); have := Int.emod_nonneg u0 (by norm_num : (12 : ℤ) ≠ 0); omega
  have habc : (a * a + b * b + c * c) % 12 = 2 := by
    have hz : (((a * a + b * b + c * c) % 12 : ℕ) : ℤ) = (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 := by
      push_cast
      rw [mod12_nat_eq' s0, mod12_nat_eq' t0, mod12_nat_eq' u0]
      simp [sq, Int.add_emod, Int.mul_emod]
    rw [hmod] at hz
    exact_mod_cast hz
  simp only [checkMod12Cover', List.all_eq_true, List.mem_range] at hcov
  have h1 := hcov a ha_lt b hb_lt c hc_lt
  simp only [habc, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_map] at h1
  obtain ⟨M, ⟨R, hRmem, rfl⟩, hhit⟩ := h1
  exact ⟨R, hRmem, hhit⟩

private lemma weyl_sort' (s' t' u' : ℤ) :
    ∃ s0 t0 u0 : ℤ,
      s0 ≥ t0 ∧ t0 ≥ u0 ∧ u0 ≥ 0 ∧
      s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = s' ^ 2 + t' ^ 2 + u' ^ 2 := by
  let a := |s'|; let b := |t'|; let c := |u'|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 = s' ^ 2 + t' ^ 2 + u' ^ 2 := by simp [a, b, c, sq_abs]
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

/-- **Generic 0-Split Rotation Cover Engine** for `Conjecture4At 3 (d ^ 2 * k + r)`. -/
theorem conjecture4_of_rotation_cover_0split (d r : ℕ) (mats : List IntMat3)
    (hd : d ^ 2 = 6 * r + 1)
    (hval : checkValidMats' (d : ℤ) (1, 0, 0) (1, 1, 0) (1, 1, 1) mats = true)
    (hcov : checkMod12Cover' mats = true) (k : ℕ) :
    Conjecture4At 3 (d ^ 2 * k + r) := by
  obtain ⟨s', t', u', hstu'⟩ := sum_three_squares_of_two_mul_odd (6 * k + 1) (by omega)
  obtain ⟨s0, t0, u0, hst, htu, hu0, hnorm⟩ := weyl_sort' s' t' u'
  have hsphere0 : s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = 2 * (6 * (k : ℤ) + 1) := by
    have hc : (2 * ((6 * k + 1 : ℕ) : ℤ)) = 2 * (6 * (k : ℤ) + 1) := by push_cast; ring
    linarith
  obtain ⟨R, hRmem, hhit⟩ := exists_mat_of_cover' hcov (by omega : (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 = 2)
  have hv := List.all_eq_true.mp hval R hRmem
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨hRorthB, hr1⟩, hr2⟩, hr3⟩
  have hnormR : (R.s s0 t0 u0) ^ 2 + (R.t s0 t0 u0) ^ 2 + (R.u s0 t0 u0) ^ 2 =
      2 * (6 * ((d ^ 2 * k + r : ℕ) : ℤ) + 1) := by
    rw [euler_rot_norm_sq R (d : ℤ) s0 t0 u0 (isOrthSim_of_B' hRorthB), hsphere0]
    have hdz : (d : ℤ) ^ 2 = 6 * (r : ℤ) + 1 := by exact_mod_cast hd
    push_cast; rw [hdz]; ring
  obtain ⟨hm1, hm2, hm3⟩ := hitsNat_sound' R s0 t0 u0 hhit
  obtain ⟨hn1, hn2, hn3⟩ := cone_nonneg_of_combo' (s0 := s0) (t0 := t0) (u0 := u0)
    (c1 := s0 - t0) (c2 := t0 - u0) (c3 := u0)
    (by omega) (by omega) (by omega) (by ring) (by ring) (by ring) hr1 hr2 hr3
  exact m3_of_orthogonal_cone (d ^ 2 * k + r) (R.s s0 t0 u0) (R.t s0 t0 u0) (R.u s0 t0 u0)
    hnormR hm1 hn1 hm2 hn2 hm3 hn3

/-- **Generic 2-Way Split Rotation Cover Engine** for `Conjecture4At 3 (d ^ 2 * k + r)`. -/
theorem conjecture4_of_rotation_cover_2split (d r : ℕ) (matsA matsB : List IntMat3)
    (hd : d ^ 2 = 6 * r + 1)
    (hvalA : checkValidMats' (d : ℤ) (1, 0, 0) (2, 1, 0) (1, 1, 1) matsA = true)
    (hcovA : checkMod12Cover' matsA = true)
    (hvalB : checkValidMats' (d : ℤ) (2, 1, 0) (1, 1, 0) (1, 1, 1) matsB = true)
    (hcovB : checkMod12Cover' matsB = true) (k : ℕ) :
    Conjecture4At 3 (d ^ 2 * k + r) := by
  obtain ⟨s', t', u', hstu'⟩ := sum_three_squares_of_two_mul_odd (6 * k + 1) (by omega)
  obtain ⟨s0, t0, u0, hst, htu, hu0, hnorm⟩ := weyl_sort' s' t' u'
  have hsphere0 : s0 ^ 2 + t0 ^ 2 + u0 ^ 2 = 2 * (6 * (k : ℤ) + 1) := by
    have hc : (2 * ((6 * k + 1 : ℕ) : ℤ)) = 2 * (6 * (k : ℤ) + 1) := by push_cast; ring
    linarith
  have hmod12 : (s0 ^ 2 + t0 ^ 2 + u0 ^ 2) % 12 = 2 := by omega
  have hdz : (d : ℤ) ^ 2 = 6 * (r : ℤ) + 1 := by exact_mod_cast hd
  by_cases hhalf : t0 - u0 ≤ s0 - t0
  · obtain ⟨R, hRmem, hhit⟩ := exists_mat_of_cover' hcovA hmod12
    have hv := List.all_eq_true.mp hvalA R hRmem
    simp only [Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨hRorthB, hr1⟩, hr2⟩, hr3⟩
    have hnormR : (R.s s0 t0 u0) ^ 2 + (R.t s0 t0 u0) ^ 2 + (R.u s0 t0 u0) ^ 2 =
        2 * (6 * ((d ^ 2 * k + r : ℕ) : ℤ) + 1) := by
      rw [euler_rot_norm_sq R (d : ℤ) s0 t0 u0 (isOrthSim_of_B' hRorthB), hsphere0]
      push_cast; rw [hdz]; ring
    obtain ⟨hm1, hm2, hm3⟩ := hitsNat_sound' R s0 t0 u0 hhit
    obtain ⟨hn1, hn2, hn3⟩ := cone_nonneg_of_combo' (s0 := s0) (t0 := t0) (u0 := u0)
      (c1 := s0 - 2 * t0 + u0) (c2 := t0 - u0) (c3 := u0)
      (by omega) (by omega) (by omega) (by ring) (by ring) (by ring) hr1 hr2 hr3
    exact m3_of_orthogonal_cone (d ^ 2 * k + r) (R.s s0 t0 u0) (R.t s0 t0 u0) (R.u s0 t0 u0)
      hnormR hm1 hn1 hm2 hn2 hm3 hn3
  · obtain ⟨R, hRmem, hhit⟩ := exists_mat_of_cover' hcovB hmod12
    have hv := List.all_eq_true.mp hvalB R hRmem
    simp only [Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨hRorthB, hr1⟩, hr2⟩, hr3⟩
    have hnormR : (R.s s0 t0 u0) ^ 2 + (R.t s0 t0 u0) ^ 2 + (R.u s0 t0 u0) ^ 2 =
        2 * (6 * ((d ^ 2 * k + r : ℕ) : ℤ) + 1) := by
      rw [euler_rot_norm_sq R (d : ℤ) s0 t0 u0 (isOrthSim_of_B' hRorthB), hsphere0]
      push_cast; rw [hdz]; ring
    obtain ⟨hm1, hm2, hm3⟩ := hitsNat_sound' R s0 t0 u0 hhit
    obtain ⟨hn1, hn2, hn3⟩ := cone_nonneg_of_combo' (s0 := s0) (t0 := t0) (u0 := u0)
      (c1 := s0 - t0) (c2 := 2 * t0 - s0 - u0) (c3 := u0)
      (by omega) (by omega) (by omega) (by ring) (by ring) (by ring) hr1 hr2 hr3
    exact m3_of_orthogonal_cone (d ^ 2 * k + r) (R.s s0 t0 u0) (R.t s0 t0 u0) (R.u s0 t0 u0)
      hnormR hm1 hn1 hm2 hn2 hm3 hn3

/-- **Generic 0-Split Rotation Cover Engine** directly for Sun's `OeisA160324.conjecture1` (`0 < a n`). -/
theorem conjecture1_of_rotation_cover_0split (d r : ℕ) (mats : List IntMat3)
    (hd : d ^ 2 = 6 * r + 1)
    (hval : checkValidMats' (d : ℤ) (1, 0, 0) (1, 1, 0) (1, 1, 1) mats = true)
    (hcov : checkMod12Cover' mats = true) (k : ℕ) :
    0 < a (d ^ 2 * k + r) :=
  conjecture1_of_conjecture4At_three _ (conjecture4_of_rotation_cover_0split d r mats hd hval hcov k)

/-- **Generic 2-Way Split Rotation Cover Engine** directly for Sun's `OeisA160324.conjecture1` (`0 < a n`). -/
theorem conjecture1_of_rotation_cover_2split (d r : ℕ) (matsA matsB : List IntMat3)
    (hd : d ^ 2 = 6 * r + 1)
    (hvalA : checkValidMats' (d : ℤ) (1, 0, 0) (2, 1, 0) (1, 1, 1) matsA = true)
    (hcovA : checkMod12Cover' matsA = true)
    (hvalB : checkValidMats' (d : ℤ) (2, 1, 0) (1, 1, 0) (1, 1, 1) matsB = true)
    (hcovB : checkMod12Cover' matsB = true) (k : ℕ) :
    0 < a (d ^ 2 * k + r) :=
  conjecture1_of_conjecture4At_three _ (conjecture4_of_rotation_cover_2split d r matsA matsB hd hvalA hcovA hvalB hcovB k)

/- Selected Phase 5 Rotation Covers from certificates/colab_phase5_multilayer_recon.json -/

private def mats31A : List IntMat3 :=
  [ ⟨18, 14, 21, 14, -27, 6, -21, -6, 22⟩,
    ⟨21, 14, 18, 6, -27, 14, -22, 6, 21⟩,
    ⟨21, 22, -6, 14, -6, 27, -18, 21, 14⟩,
    ⟨27, 6, 14, 14, -21, -18, -6, -22, 21⟩,
    ⟨27, 14, 6, -14, 18, 21, -6, 21, -22⟩,
    ⟨30, -5, 6, 6, 30, -5, -5, 6, 30⟩,
    ⟨30, 6, -5, 6, -5, 30, 5, -30, -6⟩,
    ⟨30, 6, 5, -6, 5, 30, -5, 30, -6⟩,
    ⟨21, 22, 6, 18, -21, 14, -14, 6, 27⟩,
    ⟨27, 14, 6, 6, -21, 22, -14, 18, 21⟩,
    ⟨27, 6, 14, 6, 22, -21, -14, 21, 18⟩,
    ⟨30, -5, 6, 6, 30, -5, 5, -6, -30⟩,
    ⟨30, 5, 6, -6, 30, 5, 5, 6, -30⟩,
    ⟨22, 6, 21, 6, 27, -14, -21, 14, 18⟩,
    ⟨27, 14, 6, 14, -18, -21, -6, 21, -22⟩,
    ⟨30, 5, 6, -5, -6, 30, 6, -30, -5⟩,
    ⟨22, 21, -6, 21, -18, 14, 6, -14, -27⟩,
    ⟨27, 6, 14, -14, 21, 18, -6, -22, 21⟩,
    ⟨21, 18, 14, 6, 14, -27, -22, 21, 6⟩,
    ⟨30, 5, 6, -6, 30, 5, -5, -6, 30⟩,
    ⟨21, 22, 6, 18, -21, 14, 14, -6, -27⟩,
    ⟨30, 6, -5, 6, -5, 30, -5, 30, 6⟩,
    ⟨30, 6, 5, -6, 5, 30, 5, -30, 6⟩ ]

private def mats31B : List IntMat3 :=
  [ ⟨6, 27, 14, 21, -14, 18, -22, -6, 21⟩,
    ⟨14, 18, 21, 27, -14, -6, -6, -21, 22⟩,
    ⟨14, 21, 18, 27, -6, -14, -6, 22, -21⟩,
    ⟨21, 14, 18, 22, -6, -21, -6, 27, -14⟩,
    ⟨18, 21, 14, -21, 22, -6, -14, -6, 27⟩,
    ⟨21, 18, 14, 22, -21, -6, -6, -14, 27⟩,
    ⟨14, 18, 21, 6, 21, -22, -27, 14, 6⟩,
    ⟨18, 21, 14, 14, 6, -27, 21, -22, 6⟩,
    ⟨21, 22, 6, -14, 6, 27, 18, -21, 14⟩,
    ⟨30, 5, 6, -5, -6, 30, 6, -30, -5⟩,
    ⟨30, 6, -5, 6, -5, 30, 5, -30, -6⟩,
    ⟨18, 21, 14, 21, -22, 6, -14, -6, 27⟩,
    ⟨21, 18, 14, 6, 14, -27, -22, 21, 6⟩,
    ⟨27, 6, 14, 6, 22, -21, 14, -21, -18⟩,
    ⟨27, 14, 6, 14, -18, -21, 6, -21, 22⟩,
    ⟨18, 14, 21, 21, 6, -22, -14, 27, -6⟩,
    ⟨22, 21, 6, 6, -14, 27, 21, -18, -14⟩,
    ⟨18, 14, 21, 21, 6, -22, 14, -27, 6⟩,
    ⟨22, 21, 6, 21, -18, -14, 6, -14, 27⟩,
    ⟨14, 27, 6, 18, -14, 21, 21, -6, -22⟩,
    ⟨14, 27, 6, 21, -6, -22, -18, 14, -21⟩,
    ⟨21, 18, 14, 22, -21, -6, 6, 14, -27⟩,
    ⟨27, 6, 14, 6, 22, -21, -14, 21, 18⟩ ]

private def mats43A : List IntMat3 :=
  [ ⟨25, 18, 30, 18, 25, -30, -30, 30, 7⟩,
    ⟨25, 30, 18, 18, -30, 25, -30, 7, 30⟩,
    ⟨30, 7, 30, 18, 30, -25, -25, 30, 18⟩,
    ⟨38, 9, 18, -9, 42, -2, -18, -2, 39⟩,
    ⟨42, 7, -6, 7, -6, 42, 6, -42, -7⟩,
    ⟨42, 7, 6, -7, 6, 42, 6, -42, 7⟩,
    ⟨30, 18, 25, 7, 30, -30, -30, 25, 18⟩,
    ⟨30, 30, 7, 25, -18, -30, -18, 25, -30⟩,
    ⟨39, -2, 18, -2, 42, 9, -18, -9, 38⟩,
    ⟨39, 18, 2, 2, -9, 42, 18, -38, -9⟩,
    ⟨42, 6, 7, -7, 42, 6, -6, -7, 42⟩,
    ⟨39, 18, -2, -2, 9, 42, 18, -38, 9⟩,
    ⟨42, 2, 9, -9, 18, 38, -2, -39, 18⟩,
    ⟨30, 25, 18, 30, -18, -25, -7, 30, -30⟩,
    ⟨30, 30, -7, 25, -18, 30, 18, -25, -30⟩,
    ⟨30, 7, 30, 25, -30, -18, -18, -30, 25⟩,
    ⟨42, -9, 2, 9, 38, -18, -2, -18, -39⟩,
    ⟨42, -2, 9, -9, -18, 38, 2, -39, -18⟩,
    ⟨42, 7, 6, -7, 6, 42, -6, 42, -7⟩,
    ⟨30, 18, 25, 30, -25, -18, -7, -30, 30⟩,
    ⟨30, 25, 18, 7, -30, 30, -30, 18, 25⟩,
    ⟨39, 2, 18, 2, 42, -9, 18, -9, -38⟩,
    ⟨42, 6, 7, -7, 42, 6, 6, 7, -42⟩ ]

private def mats43B : List IntMat3 :=
  [ ⟨9, 38, 18, 2, 18, -39, -42, 9, 2⟩,
    ⟨18, 38, -9, 39, -18, 2, -2, -9, -42⟩,
    ⟨18, 38, 9, 39, -18, -2, 2, 9, -42⟩,
    ⟨18, 39, 2, 38, -18, 9, 9, -2, -42⟩,
    ⟨25, 30, 18, -18, 30, -25, -30, 7, 30⟩,
    ⟨30, 25, 18, 30, -18, -25, -7, 30, -30⟩,
    ⟨30, 30, -7, 25, -18, 30, 18, -25, -30⟩,
    ⟨18, 38, 9, 2, 9, -42, -39, 18, 2⟩,
    ⟨42, 7, -6, -6, 42, 7, 7, -6, 42⟩,
    ⟨18, 39, -2, 9, -2, 42, -38, 18, 9⟩,
    ⟨30, 25, 18, 7, -30, 30, -30, 18, 25⟩,
    ⟨30, 30, 7, 25, -18, -30, -18, 25, -30⟩,
    ⟨18, 39, -2, 38, -18, -9, -9, 2, -42⟩,
    ⟨25, 18, 30, 18, 25, -30, 30, -30, -7⟩,
    ⟨30, 30, -7, -18, 25, 30, -25, 18, -30⟩,
    ⟨39, 18, 2, 2, -9, 42, 18, -38, -9⟩,
    ⟨38, 9, 18, -9, 42, -2, -18, -2, 39⟩,
    ⟨42, 9, 2, -9, 38, 18, -2, 18, -39⟩,
    ⟨18, 38, 9, -2, -9, 42, -39, 18, 2⟩,
    ⟨25, 30, 18, 30, -7, -30, -18, 30, -25⟩ ]

private def mats53A : List IntMat3 :=
  [ ⟨28, 27, 36, 27, -44, 12, -36, -12, 37⟩,
    ⟨28, 36, 27, 27, 12, -44, -36, 37, -12⟩,
    ⟨37, 36, 12, 36, -28, -27, 12, -27, 44⟩,
    ⟨45, 28, 0, 0, 0, 53, -28, 45, 0⟩,
    ⟨36, 37, 12, 28, -36, 27, -27, 12, 44⟩,
    ⟨48, 12, 19, -21, 8, 48, 8, -51, 12⟩,
    ⟨36, 12, 37, 28, 27, -36, -27, 44, 12⟩,
    ⟨48, -8, 21, 12, 51, -8, -19, 12, 48⟩,
    ⟨48, 21, 8, -12, 8, 51, -19, 48, -12⟩,
    ⟨44, 12, 27, 12, 37, -36, 27, -36, -28⟩,
    ⟨48, 8, 21, -12, 51, 8, -19, -12, 48⟩,
    ⟨48, 21, -8, 12, -8, 51, -19, 48, 12⟩,
    ⟨44, 27, 12, 12, -36, 37, 27, -28, -36⟩,
    ⟨36, 37, 12, 27, -12, -44, -28, 36, -27⟩,
    ⟨37, 36, -12, 36, -28, 27, 12, -27, -44⟩,
    ⟨44, 27, 12, 27, -28, -36, 12, -36, 37⟩,
    ⟨36, 37, 12, 27, -12, -44, 28, -36, 27⟩,
    ⟨37, 12, 36, 36, -27, -28, -12, -44, 27⟩,
    ⟨44, 27, 12, -27, 28, 36, -12, 36, -37⟩ ]

private def mats53B : List IntMat3 :=
  [ ⟨8, 48, 21, 12, 19, -48, -51, 12, -8⟩,
    ⟨12, 44, 27, 36, -27, 28, -37, -12, 36⟩,
    ⟨12, 51, 8, 19, -12, 48, -48, 8, 21⟩,
    ⟨21, 48, -8, 48, -19, 12, 8, -12, -51⟩,
    ⟨27, 36, 28, 12, -37, 36, -44, 12, 27⟩,
    ⟨27, 44, -12, -28, 27, 36, -36, 12, -37⟩,
    ⟨28, 45, 0, 45, -28, 0, 0, 0, -53⟩,
    ⟨48, 21, 8, -19, 48, -12, -12, 8, 51⟩,
    ⟨19, 48, 12, 48, -21, 8, -12, -8, 51⟩,
    ⟨21, 48, 8, 48, -19, -12, -8, 12, -51⟩,
    ⟨21, 48, 8, -8, 12, -51, -48, 19, 12⟩,
    ⟨27, 28, 36, 12, 36, -37, -44, 27, 12⟩,
    ⟨48, 8, 21, -12, 51, 8, -19, -12, 48⟩,
    ⟨48, 12, 19, -8, 51, -12, -21, 8, 48⟩,
    ⟨28, 45, 0, 0, 0, -53, -45, 28, 0⟩,
    ⟨36, 37, 12, -28, 36, -27, -27, 12, 44⟩,
    ⟨44, 12, 27, 12, 37, -36, -27, 36, 28⟩ ]

private def mats55 : List IntMat3 :=
  [ ⟨30, 30, 35, 19, 30, -42, -42, 35, 6⟩,
    ⟨30, 30, 35, 30, 19, -42, -35, 42, -6⟩,
    ⟨35, 42, 6, 30, -30, 35, 30, -19, -42⟩,
    ⟨42, 30, -19, 35, -30, 30, 6, -35, -42⟩,
    ⟨45, 10, 30, -10, 54, -3, -30, -3, 46⟩,
    ⟨45, 30, 10, 30, -46, 3, 10, 3, -54⟩,
    ⟨35, 42, -6, 30, -19, 42, 30, -30, -35⟩,
    ⟨42, 19, 30, -35, 30, 30, -6, -42, 35⟩,
    ⟨42, 19, 30, 6, 42, -35, -35, 30, 30⟩,
    ⟨46, -3, 30, 30, 10, -45, 3, -54, -10⟩,
    ⟨54, 10, 3, -10, 45, 30, -3, 30, -46⟩,
    ⟨30, 42, 19, 30, -35, 30, -35, 6, 42⟩,
    ⟨46, 30, -3, 30, -45, 10, 3, -10, -54⟩,
    ⟨45, 10, 30, -18, 51, 10, -26, -18, 45⟩,
    ⟨45, 26, 18, 30, -45, -10, 10, 18, -51⟩,
    ⟨45, 30, 10, -26, 45, -18, -18, 10, 51⟩,
    ⟨46, 30, -3, -30, 45, -10, 3, -10, -54⟩,
    ⟨30, 35, 30, 19, -42, 30, -42, 6, 35⟩,
    ⟨35, 42, -6, 30, -19, 42, -30, 30, 35⟩,
    ⟨42, 19, 30, 35, -30, -30, -6, -42, 35⟩,
    ⟨42, 30, 19, -6, 35, -42, -35, 30, 30⟩,
    ⟨51, 10, 18, -18, 45, 26, 10, 30, -45⟩ ]

private lemma mats31A_valid : checkValidMats' 31 (1, 0, 0) (2, 1, 0) (1, 1, 1) mats31A = true := by decide
private lemma mats31A_cover : checkMod12Cover' mats31A = true := by decide
private lemma mats31B_valid : checkValidMats' 31 (2, 1, 0) (1, 1, 0) (1, 1, 1) mats31B = true := by decide
private lemma mats31B_cover : checkMod12Cover' mats31B = true := by decide

private lemma mats43A_valid : checkValidMats' 43 (1, 0, 0) (2, 1, 0) (1, 1, 1) mats43A = true := by decide
private lemma mats43A_cover : checkMod12Cover' mats43A = true := by decide
private lemma mats43B_valid : checkValidMats' 43 (2, 1, 0) (1, 1, 0) (1, 1, 1) mats43B = true := by decide
private lemma mats43B_cover : checkMod12Cover' mats43B = true := by decide

private lemma mats53A_valid : checkValidMats' 53 (1, 0, 0) (2, 1, 0) (1, 1, 1) mats53A = true := by decide
private lemma mats53A_cover : checkMod12Cover' mats53A = true := by decide
private lemma mats53B_valid : checkValidMats' 53 (2, 1, 0) (1, 1, 0) (1, 1, 1) mats53B = true := by decide
private lemma mats53B_cover : checkMod12Cover' mats53B = true := by decide

private lemma mats55_valid : checkValidMats' 55 (1, 0, 0) (1, 1, 0) (1, 1, 1) mats55 = true := by decide
private lemma mats55_cover : checkMod12Cover' mats55 = true := by decide

/-- Unconditional positive-density progression for `m = 3` (`d = 31`, `961 * k + 160`). -/
theorem conjecture4_m3_pos_density_31 (k : ℕ) : Conjecture4At 3 (961 * k + 160) :=
  conjecture4_of_rotation_cover_2split 31 160 mats31A mats31B (by norm_num)
    mats31A_valid mats31A_cover mats31B_valid mats31B_cover k

/-- Unconditional positive-density progression for `m = 3` (`d = 43`, `1849 * k + 308`). -/
theorem conjecture4_m3_pos_density_43 (k : ℕ) : Conjecture4At 3 (1849 * k + 308) :=
  conjecture4_of_rotation_cover_2split 43 308 mats43A mats43B (by norm_num)
    mats43A_valid mats43A_cover mats43B_valid mats43B_cover k

/-- Unconditional positive-density progression for `m = 3` (`d = 53`, `2809 * k + 468`). -/
theorem conjecture4_m3_pos_density_53 (k : ℕ) : Conjecture4At 3 (2809 * k + 468) :=
  conjecture4_of_rotation_cover_2split 53 468 mats53A mats53B (by norm_num)
    mats53A_valid mats53A_cover mats53B_valid mats53B_cover k

/-- Unconditional positive-density progression for `m = 3` (`d = 55`, `3025 * k + 504`). -/
theorem conjecture4_m3_pos_density_55 (k : ℕ) : Conjecture4At 3 (3025 * k + 504) :=
  conjecture4_of_rotation_cover_0split 55 504 mats55 (by norm_num)
    mats55_valid mats55_cover k

theorem conjecture2_m3_pos_density_31 (k : ℕ) : Conjecture2At 3 (961 * k + 160) :=
  conjecture2At_of_conjecture4At 3 _ (by omega) (conjecture4_m3_pos_density_31 k)
theorem conjecture2_m3_pos_density_43 (k : ℕ) : Conjecture2At 3 (1849 * k + 308) :=
  conjecture2At_of_conjecture4At 3 _ (by omega) (conjecture4_m3_pos_density_43 k)
theorem conjecture2_m3_pos_density_53 (k : ℕ) : Conjecture2At 3 (2809 * k + 468) :=
  conjecture2At_of_conjecture4At 3 _ (by omega) (conjecture4_m3_pos_density_53 k)
theorem conjecture2_m3_pos_density_55 (k : ℕ) : Conjecture2At 3 (3025 * k + 504) :=
  conjecture2At_of_conjecture4At 3 _ (by omega) (conjecture4_m3_pos_density_55 k)

/-- Unconditional positive-density progression for Sun's `conjecture1` (`d = 31`, density `1/961`). -/
theorem conjecture1_pos_density_31 (k : ℕ) : 0 < a (961 * k + 160) :=
  conjecture1_of_conjecture4At_three _ (conjecture4_m3_pos_density_31 k)

/-- Unconditional positive-density progression for Sun's `conjecture1` (`d = 43`, density `1/1849`). -/
theorem conjecture1_pos_density_43 (k : ℕ) : 0 < a (1849 * k + 308) :=
  conjecture1_of_conjecture4At_three _ (conjecture4_m3_pos_density_43 k)

/-- Unconditional positive-density progression for Sun's `conjecture1` (`d = 53`, density `1/2809`). -/
theorem conjecture1_pos_density_53 (k : ℕ) : 0 < a (2809 * k + 468) :=
  conjecture1_of_conjecture4At_three _ (conjecture4_m3_pos_density_53 k)

/-- Unconditional positive-density progression for Sun's `conjecture1` (`d = 55`, density `1/3025`). -/
theorem conjecture1_pos_density_55 (k : ℕ) : 0 < a (3025 * k + 504) :=
  conjecture1_of_conjecture4At_three _ (conjecture4_m3_pos_density_55 k)

/-- **Combined Phase 5 Union Theorem for Sun's `conjecture1`**:
Every `n : ℕ` for which `d² ∣ 6n + 1` for ANY `d ∈ [49, 35, 31, 43, 53, 55]` satisfies `0 < a n`. -/
theorem conjecture1_of_dvd_union_phase5 (n : ℕ)
    (h : ∃ d ∈ ([49, 35, 31, 43, 53, 55] : List ℕ), d ^ 2 ∣ 6 * n + 1) :
    0 < a n := by
  obtain ⟨d, hd, ⟨m, hm⟩⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · have hk : n = 2401 * (m / 6) + 400 := by omega
    rw [hk]; exact conjecture1_pos_density_49 (m / 6)
  · have hk : n = 1225 * (m / 6) + 204 := by omega
    rw [hk]; exact conjecture1_pos_density_35 (m / 6)
  · have hk : n = 961 * (m / 6) + 160 := by omega
    rw [hk]; exact conjecture1_pos_density_31 (m / 6)
  · have hk : n = 1849 * (m / 6) + 308 := by omega
    rw [hk]; exact conjecture1_pos_density_43 (m / 6)
  · have hk : n = 2809 * (m / 6) + 468 := by omega
    rw [hk]; exact conjecture1_pos_density_53 (m / 6)
  · have hk : n = 3025 * (m / 6) + 504 := by omega
    rw [hk]; exact conjecture1_pos_density_55 (m / 6)

/-- Exact inclusion-exclusion asymptotic density of `⋃_{d ∈ L} {n : ℕ | d² ∣ 6n + 1}` in `ℚ`. -/
def exactUnionDensityQ : List ℕ → ℚ
  | [] => 0
  | d :: rest =>
    exactUnionDensityQ rest +
      (1 : ℚ) / (d ^ 2 : ℚ) -
      exactUnionDensityQ (rest.map (Nat.lcm d))
termination_by L => L.length
decreasing_by all_goals simp

/-- **Phase 5 Exact Union Density Certificate**:
The combined asymptotic density of the six unconditionally verified `conjecture1`
progressions `{49, 35, 31, 43, 53, 55}` equals `65409522221 / 18832103971373`
(`≈ 0.34733%`), strictly exceeding `1 / 400` (`0.25%`). -/
theorem conjecture1_union_density_gt_quarter_percent :
    exactUnionDensityQ [49, 35, 31, 43, 53, 55] = 65409522221 / 18832103971373 ∧
    (1 : ℚ) / 400 < exactUnionDensityQ [49, 35, 31, 43, 53, 55] := by
  have heq : exactUnionDensityQ [49, 35, 31, 43, 53, 55] = 65409522221 / 18832103971373 := by
    norm_num [exactUnionDensityQ, Nat.lcm]
  refine ⟨heq, ?_⟩
  rw [heq]; norm_num

end OeisA160324
