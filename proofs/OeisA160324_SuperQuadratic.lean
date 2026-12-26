module

public import FormalConjectures.OEIS.«160324»
public import OeisA160324_Target1
public import GaussEureka
public import OeisA160324_Quadratic

/-!
# OEIS A160324 Phase 3 — 6-Permutation Covering, Cubic `conjecture2`, & Unbounded Families

Building strictly on the immutable Phase 1–2 verified modules (`GaussEureka`,
`OeisA160324_Target1`, `OeisA160324_Quadratic`), we prove unconditionally (zero gaps,
zero `native_decide`, standard Lean axioms only):

1. `canonical_covers_of_six_perm`: exact 6-permutation adjacent-spread covering theorem
   (`2 * min d1 d2 ≤ m - 2 ∧ |d1 - d2| ≤ m - 2`), doubling the allowable spread to `2 * (m - 2)`.
2. `tri_split_mod3` & `gauss_eureka_nonskew`: exact mod-3 triangular splitting eliminating skewed
   `(a, 0, 0)` witnesses for all `Q ≥ 4`, powering `conjecture4_beyond_quadratic`
   (`∀ m > 2, ∀ n ≤ m * (m + 2), Conjecture4At m n`).
3. `eureka_step_overlap_tight` & `conjecture4_tight_interval`: tightened cross-level overlap
   yielding `conjecture4` with strict remainder budget `r ≤ m - 4` on `[2m + 3, m * (m - 1)]`
   for all `m ≥ 5`.
4. `conjecture2_cubic_exact` & `conjecture2_cubic`: unconditional **cubic `Ω(m³)` regime**
   for `OeisA160324.conjecture2` (`∀ m ≥ 12, ∀ n ≤ m ^ 3 / 4, Conjecture2At m n`).
5. Explicit unbounded (`n → ∞`) infinite families for both `conjecture4` and `conjecture2`,
   plus three exact quadratic infinite families for the zero-remainder `m = 3` case.
-/

@[expose] public section

namespace OeisA160324

/- Local self-contained helpers (keeping Phase 1–2 modules untouched) -/

private lemma tri_mono' {x y : ℕ} (h : x ≤ y) : tri x ≤ tri y := by
  have h1 := two_mul_tri x
  have h2 := two_mul_tri y
  have h3 : x * (x - 1) ≤ y * (y - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

private lemma tri_succ' (x : ℕ) : tri (x + 1) = tri x + x := by
  have h1 := two_mul_tri (x + 1)
  have h2 := two_mul_tri x
  cases x with
  | zero => simp [tri]
  | succ k =>
    have h1' : 2 * tri (k + 1 + 1) = (k + 1 + 1) * (k + 1) := by simpa using h1
    have h2' : 2 * tri (k + 1) = (k + 1) * k := by simpa using h2
    have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    omega

private lemma two_mul_tri_int' (x : ℕ) : (2 : ℤ) * (tri x : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  have h := two_mul_tri x
  cases x with
  | zero => simp [tri]
  | succ k =>
    have hc : ((2 * tri (k + 1) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hc ⊢; linarith

private lemma covers_tri_window' (m x1 x2 x3 v n : ℕ) (hm : 1 ≤ m)
    (hv : (m - 1) * (tri x1 + tri x2 + tri x3) + (tri x2 + 2 * tri x3) + (x1 + x2 + x3) = v)
    (hlo : v ≤ n) (hhi : n ≤ v + (m - 3)) :
    Conjecture4At m n := by
  have heq : polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 = v := by
    rw [three_polygonal_decomp m x1 x2 x3 hm, hv]
  exact covers_window m x1 x2 x3 n (by rw [heq]; exact hlo) (by rw [heq]; exact hhi)

private lemma perm_with_zero_flips_covers' (m c b a : ℕ) (hm : 3 ≤ m) :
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
    fun n hlo hhi => covers_tri_window' m c b a base n (by omega) rfl hlo hhi
  have h1 : ∀ n, base + (if c = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window' m (bump c) b a (base + (if c = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, hval_bump c]; dsimp only [base]; omega) hlo hhi
  have h2 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window' m (bump c) (bump b) a
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, htri_bump b, hval_bump c, hval_bump b]; dsimp only [base]; omega) hlo hhi
  have h3 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) + (m - 3) →
      Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window' m (bump c) (bump b) (bump a)
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, htri_bump b, htri_bump a, hval_bump c, hval_bump b, hval_bump a]; dsimp only [base]; omega) hlo hhi
  have h01 := stitch_intervals h0 h1 (by split_ifs <;> omega) hm
  have h02 := stitch_intervals h01 h2 (by split_ifs <;> omega) hm
  have h03 := stitch_intervals h02 h3 (by split_ifs <;> omega) hm
  intro n hlo hhi
  have hzc : zCount a b c =
      (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) := by
    unfold zCount; omega
  exact h03 n hlo (by omega)

/- Part 1: Exact 6-Permutation Adjacent-Spread Covering Theorem -/

/-- **Exact 6-permutation covering theorem**: for any canonical triple `(a ≥ b ≥ c)` with
`d1 = tri a - tri b` and `d2 = tri b - tri c`, all 6 permutations together with `zCount` zero-flips
cover `[Bmin m a b c, Bmax m a b c + (m - 3)]` whenever
`2 * min d1 d2 ≤ m - 2` and `|d1 - d2| ≤ m - 2`. This doubles the allowable total spread
`tri a - tri c` up to `2 * (m - 2)`. -/
theorem canonical_covers_of_six_perm (m a b c : ℕ) (hm : 3 ≤ m)
    (hcan : Canonical a b c)
    (hmin : 2 * min (tri a - tri b) (tri b - tri c) ≤ m - 2)
    (hdiff1 : tri a - tri b ≤ (tri b - tri c) + (m - 2))
    (hdiff2 : tri b - tri c ≤ (tri a - tri b) + (m - 2)) :
    ∀ n, Bmin m a b c ≤ n → n ≤ Bmax m a b c + (m - 3) → Conjecture4At m n := by
  have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono' hcan.2.1, tri_mono' hcan.1⟩
  let Q := tri a + tri b + tri c
  let S := a + b + c
  have h_abc : ∀ n, (m - 1) * Q + (tri b + 2 * tri c) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri c) + S + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window' m a b c _ n (by omega) rfl hlo hhi
  have h_bac : ∀ n, (m - 1) * Q + (tri a + 2 * tri c) + S ≤ n →
      n ≤ (m - 1) * Q + (tri a + 2 * tri c) + S + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window' m b a c _ n (by omega) (by
      have h1 : tri b + tri a + tri c = Q := by omega
      have h2 : b + a + c = S := by omega
      rw [h1, h2]) hlo hhi
  have h_acb : ∀ n, (m - 1) * Q + (tri c + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri c + 2 * tri b) + S + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window' m a c b _ n (by omega) (by
      have h1 : tri a + tri c + tri b = Q := by omega
      have h2 : a + c + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_bca : ∀ n, (m - 1) * Q + (tri c + 2 * tri a) + S ≤ n →
      n ≤ (m - 1) * Q + (tri c + 2 * tri a) + S + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window' m b c a _ n (by omega) (by
      have h1 : tri b + tri c + tri a = Q := by omega
      have h2 : b + c + a = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cab : ∀ n, (m - 1) * Q + (tri a + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri a + 2 * tri b) + S + (m - 3) → Conjecture4At m n :=
    fun n hlo hhi => covers_tri_window' m c a b _ n (by omega) (by
      have h1 : tri c + tri a + tri b = Q := by omega
      have h2 : c + a + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cba : ∀ n, (m - 1) * Q + (tri b + 2 * tri a) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri a) + S + zCount a b c + (m - 3) → Conjecture4At m n := by
    intro n hlo hhi
    have h1 : tri c + tri b + tri a = Q := by omega
    have h2 : c + b + a = S := by omega
    exact perm_with_zero_flips_covers' m c b a hm n (by rw [h1, h2]; exact hlo) (by rw [h1, h2]; exact hhi)
  by_cases hcase : tri a - tri b ≤ tri b - tri c
  · have h12 := stitch_intervals h_abc h_bac (by omega) hm
    have h13 := stitch_intervals h12 h_acb (by omega) hm
    have h14 := stitch_intervals h13 h_bca (by omega) hm
    have h15 := stitch_intervals h14 h_cab (by omega) hm
    have h16 := stitch_intervals h15 h_cba (by omega) hm
    intro n hlo hhi
    exact h16 n (by simpa [Bmin, Q, S] using hlo) (by simpa [Bmax, Q, S] using hhi)
  · have h12 := stitch_intervals h_abc h_acb (by omega) hm
    have h13 := stitch_intervals h12 h_bac (by omega) hm
    have h14 := stitch_intervals h13 h_cab (by omega) hm
    have h15 := stitch_intervals h14 h_bca (by omega) hm
    have h16 := stitch_intervals h15 h_cba (by omega) hm
    intro n hlo hhi
    exact h16 n (by simpa [Bmin, Q, S] using hlo) (by simpa [Bmax, Q, S] using hhi)

/- Part 2: Mod-3 Triangular Splitting & `conjecture4` Beyond `m * (m + 1)` -/

/-- **Exact Mod-3 Triangular Splitting Identity**: every triangular number `tri a` with `a ≥ 4`
decomposes into three strictly smaller triangular numbers forming a non-skew canonical triple
with spread at most `tri a / 2`:
- `tri (3k)     = tri (2k)     + tri (2k)     + tri (k + 1)`
- `tri (3k + 1) = tri (2k + 1) + tri (2k + 1) + tri k`
- `tri (3k + 2) = tri (2k + 2) + tri (2k + 1) + tri (k + 1)`. -/
theorem tri_split_mod3 (a : ℕ) (ha : 4 ≤ a) :
    ∃ a' b' c' : ℕ, Canonical a' b' c' ∧
      tri a = tri a' + tri b' + tri c' ∧
      ¬ (b' = 0 ∧ c' = 0) ∧
      2 * (tri a' - tri c') ≤ tri a := by
  have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with hr0 | hr1 | hr2
  · let k := a / 3
    have ha_eq : a = 3 * k := by omega
    have hk2 : 2 ≤ k := by omega
    refine ⟨2 * k, 2 * k, k + 1, ⟨le_rfl, by omega, by omega, by omega, by omega⟩, ?_, by omega, ?_⟩
    · have h0 := two_mul_tri_int' a
      have h1 := two_mul_tri_int' (2 * k)
      have h2 := two_mul_tri_int' (k + 1)
      push_cast at h1 h2
      have hac : (a : ℤ) = 3 * (k : ℤ) := by exact_mod_cast ha_eq
      have hz : (tri a : ℤ) = 2 * (tri (2 * k) : ℤ) + (tri (k + 1) : ℤ) := by nlinarith
      exact_mod_cast (by linarith : (tri a : ℤ) = (tri (2 * k) : ℤ) + (tri (2 * k) : ℤ) + (tri (k + 1) : ℤ))
    · have h0 := two_mul_tri_int' a
      have h1 := two_mul_tri_int' (2 * k)
      have h2 := two_mul_tri_int' (k + 1)
      push_cast at h1 h2
      have hac : (a : ℤ) = 3 * (k : ℤ) := by exact_mod_cast ha_eq
      have hle : (2 : ℤ) * ((tri (2 * k) : ℤ) - (tri (k + 1) : ℤ)) ≤ (tri a : ℤ) := by nlinarith
      have hmono : tri (k + 1) ≤ tri (2 * k) := tri_mono' (by omega)
      omega
  · let k := a / 3
    have ha_eq : a = 3 * k + 1 := by omega
    have hk1 : 1 ≤ k := by omega
    let c' := if k = 1 then 0 else k
    have hc_tri : tri c' = tri k := by by_cases hk : k = 1 <;> simp [c', hk, tri]
    have hc_ne1 : c' ≠ 1 := by by_cases hk : k = 1 <;> simp [c', hk]
    have hc_le : c' ≤ 2 * k + 1 := by by_cases hk : k = 1 <;> simp [c', hk]; omega
    refine ⟨2 * k + 1, 2 * k + 1, c', ⟨le_rfl, hc_le, by omega, by omega, hc_ne1⟩, ?_, by omega, ?_⟩
    · have h0 := two_mul_tri_int' a
      have h1 := two_mul_tri_int' (2 * k + 1)
      have h2 := two_mul_tri_int' k
      push_cast at h1 h2
      have hac : (a : ℤ) = 3 * (k : ℤ) + 1 := by exact_mod_cast ha_eq
      have hz : (tri a : ℤ) = (tri (2 * k + 1) : ℤ) + (tri (2 * k + 1) : ℤ) + (tri k : ℤ) := by nlinarith
      rw [hc_tri]; exact_mod_cast hz
    · have h0 := two_mul_tri_int' a
      have h1 := two_mul_tri_int' (2 * k + 1)
      have h2 := two_mul_tri_int' k
      push_cast at h1 h2
      have hac : (a : ℤ) = 3 * (k : ℤ) + 1 := by exact_mod_cast ha_eq
      have hle : (2 : ℤ) * ((tri (2 * k + 1) : ℤ) - (tri k : ℤ)) ≤ (tri a : ℤ) := by nlinarith
      have hmono : tri k ≤ tri (2 * k + 1) := tri_mono' (by omega)
      rw [hc_tri]; omega
  · let k := a / 3
    have ha_eq : a = 3 * k + 2 := by omega
    have hk1 : 1 ≤ k := by omega
    refine ⟨2 * k + 2, 2 * k + 1, k + 1, ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_, by omega, ?_⟩
    · have h0 := two_mul_tri_int' a
      have h1 := two_mul_tri_int' (2 * k + 2)
      have h2 := two_mul_tri_int' (2 * k + 1)
      have h3 := two_mul_tri_int' (k + 1)
      push_cast at h1 h2 h3
      have hac : (a : ℤ) = 3 * (k : ℤ) + 2 := by exact_mod_cast ha_eq
      have hz : (tri a : ℤ) = (tri (2 * k + 2) : ℤ) + (tri (2 * k + 1) : ℤ) + (tri (k + 1) : ℤ) := by nlinarith
      exact_mod_cast hz
    · have h0 := two_mul_tri_int' a
      have h1 := two_mul_tri_int' (2 * k + 2)
      have h2 := two_mul_tri_int' (k + 1)
      push_cast at h1 h2
      have hac : (a : ℤ) = 3 * (k : ℤ) + 2 := by exact_mod_cast ha_eq
      have hle : (2 : ℤ) * ((tri (2 * k + 2) : ℤ) - (tri (k + 1) : ℤ)) ≤ (tri a : ℤ) := by nlinarith
      have hmono : tri (k + 1) ≤ tri (2 * k + 2) := tri_mono' (by omega)
      omega

/-- **Non-skew canonical Gauss Eureka Theorem**: every `Q ≥ 4` is a sum of three triangular
numbers with canonical ordering `a ≥ b ≥ c`, no `1`s, and `¬ (b = 0 ∧ c = 0)`. -/
theorem gauss_eureka_nonskew (Q : ℕ) (hQ : 4 ≤ Q) :
    ∃ a b c : ℕ, Canonical a b c ∧ Q = tri a + tri b + tri c ∧ ¬ (b = 0 ∧ c = 0) := by
  obtain ⟨a, b, c, hcan, hsum⟩ := gauss_eureka_canonical Q
  by_cases hsk : b = 0 ∧ c = 0
  · have hta : tri a = Q := by rw [hsk.1, hsk.2, tri_zero] at hsum; omega
    have ha4 : 4 ≤ a := by
      by_contra hlt; push Not at hlt
      have hle := tri_mono' (show a ≤ 3 by omega)
      simp only [tri_three] at hle; omega
    obtain ⟨a', b', c', hcan', hsplit, hns', _⟩ := tri_split_mod3 a ha4
    exact ⟨a', b', c', hcan', by omega, hns'⟩
  · exact ⟨a, b, c, hcan, hsum, hsk⟩

/-- Single-`Q` covering lemma for `m ≥ 5`, `Q ≤ m + 2`, and ANY non-skew canonical triple. -/
private theorem canonical_covers_upto_m_add_two (m a b c : ℕ) (hm : 5 ≤ m)
    (hcan : Canonical a b c) (hns : ¬ (b = 0 ∧ c = 0))
    (hQ_le : tri a + tri b + tri c ≤ m + 2) :
    ∀ n, Bmin m a b c ≤ n → n ≤ min (Bmax m a b c + (m - 3)) (m * (m + 2)) → Conjecture4At m n := by
  have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono' hcan.2.1, tri_mono' hcan.1⟩
  by_cases h6 : 2 * min (tri a - tri b) (tri b - tri c) ≤ m - 2 ∧
      tri a - tri b ≤ (tri b - tri c) + (m - 2) ∧
      tri b - tri c ≤ (tri a - tri b) + (m - 2)
  · intro n hlo hhi
    exact canonical_covers_of_six_perm m a b c (by omega) hcan h6.1 h6.2.1 h6.2.2
      n hlo (le_trans hhi (min_le_left _ _))
  · by_cases hmin_big : m - 1 ≤ 2 * min (tri a - tri b) (tri b - tri c)
    · -- Only possible case: m = 7, (a, b, c) = (4, 3, 0)
      have hb_ge3 : 3 ≤ b := by
        by_contra hlt; push Not at hlt
        have hb2 : b ≤ 2 := by omega
        have htb_le : tri b ≤ 1 := by
          have := tri_mono' hb2; simpa [tri_two] using this
        omega
      have ha_ge4 : 4 ≤ a := by
        by_contra hlt; push Not at hlt
        have ha3 : a ≤ 3 := by omega
        have hb3 : b = 3 := by have := hcan.1; omega
        have hta3 : tri a = 3 := by have := tri_mono' ha3; simp only [tri_three] at this; subst hb3; simp [tri_three] at hta; omega
        have htb3 : tri b = 3 := by simp [hb3, tri_three]
        omega
      have htb_ge3 : 3 ≤ tri b := by have := tri_mono' hb_ge3; simpa [tri_three] using this
      have hta_ge6 : 6 ≤ tri a := by have := tri_mono' ha_ge4; simpa [show tri 4 = 6 by decide] using this
      have hm7 : m = 7 := by omega
      have hQ9 : tri a + tri b + tri c = 9 := by omega
      have hta6 : tri a = 6 := by omega
      have htb3 : tri b = 3 := by omega
      have htc0 : tri c = 0 := by omega
      have ha4 : a = 4 := by
        by_contra hne; have : 5 ≤ a := by omega
        have := tri_mono' this; simp [show tri 5 = 10 by decide] at this; omega
      have hb3 : b = 3 := by
        by_contra hne; have : 4 ≤ b := by omega
        have := tri_mono' this; simp [show tri 4 = 6 by decide] at this; omega
      have hc0 : c = 0 := by
        have := hcan.2.2.2.2
        by_contra hne; have : 2 ≤ c := by omega
        have := tri_mono' this; simp [tri_two] at this; omega
      subst hm7 ha4 hb3 hc0
      have h1 : ∀ n, 64 ≤ n → n ≤ 68 → Conjecture4At 7 n := fun n hlo hhi =>
        covers_tri_window' 7 4 3 0 64 n (by omega) (by decide) hlo (by omega)
      have h2 : ∀ n, 67 ≤ n → n ≤ 71 → Conjecture4At 7 n := fun n hlo hhi =>
        covers_tri_window' 7 3 4 0 67 n (by omega) (by decide) hlo (by omega)
      have h3 : ∀ n, 68 ≤ n → n ≤ 72 → Conjecture4At 7 n := fun n hlo hhi =>
        covers_tri_window' 7 3 4 1 68 n (by omega) (by decide) hlo (by omega)
      have h4 : ∀ n, 73 ≤ n → n ≤ 77 → Conjecture4At 7 n := fun n hlo hhi =>
        covers_tri_window' 7 3 0 4 73 n (by omega) (by decide) hlo (by omega)
      have h5 : ∀ n, 73 ≤ n → n ≤ 77 → Conjecture4At 7 n := fun n hlo hhi =>
        covers_tri_window' 7 0 4 3 73 n (by omega) (by decide) hlo (by omega)
      have h6' : ∀ n, 76 ≤ n → n ≤ 80 → Conjecture4At 7 n := fun n hlo hhi =>
        covers_tri_window' 7 0 3 4 76 n (by omega) (by decide) hlo (by omega)
      have h7 : ∀ n, 77 ≤ n → n ≤ 81 → Conjecture4At 7 n := fun n hlo hhi =>
        covers_tri_window' 7 1 3 4 77 n (by omega) (by decide) hlo (by omega)
      intro n hlo hhi
      have hBmin : Bmin 7 4 3 0 = 64 := by decide
      have hBmax : Bmax 7 4 3 0 = 77 := by decide
      have hn_lo : 64 ≤ n := by omega
      have hn_hi : n ≤ 81 := by have := le_trans hhi (min_le_left _ _); omega
      by_cases c1 : n ≤ 68; · exact h1 n hn_lo c1
      by_cases c2 : n ≤ 72; · exact h3 n (by omega) c2
      by_cases c3 : n ≤ 77; · exact h4 n (by omega) c3
      exact h7 n (by omega) hn_hi
    · have hmin_ok : 2 * min (tri a - tri b) (tri b - tri c) ≤ m - 2 := by omega
      have hd2_ok : tri b - tri c ≤ (tri a - tri b) + (m - 2) := by omega
      have hd1_big : (tri b - tri c) + (m - 1) ≤ tri a - tri b := by omega
      -- Forces tri b ≤ 1, hence b = 2 and c ∈ {0, 2}
      have htb_le1 : tri b ≤ 1 := by omega
      have hb2 : b = 2 := by
        have h1 := hcan.2.2.2.1
        have h2 : b ≠ 0 := by intro hb0; have := hcan.2.1; omega
        by_contra hne; have : 3 ≤ b := by omega
        have := tri_mono' this; simp [tri_three] at this; omega
      have hc_cases : c = 0 ∨ c = 2 := by
        have hcb : c ≤ 2 := by have := hcan.2.1; omega
        have hc1 := hcan.2.2.2.2
        omega
      rcases hc_cases with rfl | rfl
      · -- Boundary case b = 2, c = 0, forcing tri a = m + 1
        subst hb2
        have hta_eq : tri a = m + 1 := by simp [tri_two, tri_zero] at hd1_big hQ_le ⊢; omega
        have ha_ne0 : a ≠ 0 := by intro h0; subst h0; simp [tri_zero] at hta_eq
        let Q := m + 2
        have hq_eq : tri a + tri 2 + tri 0 = Q := by simp [Q, hta_eq, tri_two, tri_zero]
        let base0 := (m - 1) * Q + a + 2
        have h1 : ∀ n, base0 + 1 ≤ n → n ≤ base0 + 1 + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m a 2 0 _ n (by omega)
            (by rw [hq_eq]; simp only [base0, tri_two, tri_zero]; omega) hlo hhi
        have h2 : ∀ n, base0 + 2 ≤ n → n ≤ base0 + 2 + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m a 2 1 _ n (by omega)
            (by have hq : tri a + tri 2 + tri 1 = Q := by simp [Q, hta_eq, tri_two, tri_one]
                rw [hq]; simp only [base0, tri_two, tri_one]; omega) hlo hhi
        have h3 : ∀ n, base0 + 3 ≤ n → n ≤ base0 + 3 + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m a 1 2 _ n (by omega)
            (by have hq : tri a + tri 1 + tri 2 = Q := by simp [Q, hta_eq, tri_one, tri_two]
                rw [hq]; simp only [base0, tri_one, tri_two]; omega) hlo hhi
        have h4 : ∀ n, base0 + (m + 1) ≤ n → n ≤ base0 + (m + 1) + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m 2 a 0 _ n (by omega)
            (by have hq : tri 2 + tri a + tri 0 = Q := by simp [Q, hta_eq, tri_two, tri_zero]; omega
                rw [hq]; simp only [base0, hta_eq, tri_zero]; omega) hlo hhi
        have h5 : ∀ n, base0 + (m + 2) ≤ n → n ≤ base0 + (m + 2) + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m 2 a 1 _ n (by omega)
            (by have hq : tri 2 + tri a + tri 1 = Q := by simp [Q, hta_eq, tri_two, tri_one]; omega
                rw [hq]; simp only [base0, hta_eq, tri_one]; omega) hlo hhi
        have h6' : ∀ n, base0 + (m + 4) ≤ n → n ≤ base0 + (m + 4) + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m 1 a 2 _ n (by omega)
            (by have hq : tri 1 + tri a + tri 2 = Q := by simp [Q, hta_eq, tri_one, tri_two]
                rw [hq]; simp only [base0, hta_eq, tri_two]; omega) hlo hhi
        have h7 : ∀ n, base0 + (2 * m + 2) ≤ n → n ≤ base0 + (2 * m + 2) + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m 2 0 a _ n (by omega)
            (by have hq : tri 2 + tri 0 + tri a = Q := by simp [Q, hta_eq, tri_two, tri_zero]; omega
                rw [hq]; simp only [base0, hta_eq, tri_zero]; omega) hlo hhi
        have h8 : ∀ n, base0 + (2 * m + 3) ≤ n → n ≤ base0 + (2 * m + 3) + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m 2 1 a _ n (by omega)
            (by have hq : tri 2 + tri 1 + tri a = Q := by simp [Q, hta_eq, tri_two, tri_one]; omega
                rw [hq]; simp only [base0, hta_eq, tri_one]; omega) hlo hhi
        have h9 : ∀ n, base0 + (2 * m + 4) ≤ n → n ≤ base0 + (2 * m + 4) + (m - 3) → Conjecture4At m n :=
          fun n hlo hhi => covers_tri_window' m 1 2 a _ n (by omega)
            (by have hq : tri 1 + tri 2 + tri a = Q := by simp [Q, hta_eq, tri_one, tri_two]; omega
                rw [hq]; simp only [base0, hta_eq, tri_two]; omega) hlo hhi
        have hA := stitch_intervals (stitch_intervals h1 h2 (by omega) (by omega)) h3 (by omega) (by omega)
        have hB := stitch_intervals (stitch_intervals h4 h5 (by omega) (by omega)) h6' (by omega) (by omega)
        have hC := stitch_intervals (stitch_intervals h7 h8 (by omega) (by omega)) h9 (by omega) (by omega)
        have hABC := stitch_intervals (stitch_intervals hA hB (by omega) (by omega)) hC (by omega) (by omega)
        intro n hlo hhi
        have hBmin : Bmin m a 2 0 = base0 + 1 := by
          unfold Bmin; rw [hq_eq]; simp only [base0, tri_two, tri_zero]; omega
        have hBmax : Bmax m a 2 0 = base0 + (2 * m + 4) := by
          unfold Bmax; rw [hq_eq]; simp [base0, zCount, hta_eq, tri_two, ha_ne0]; omega
        exact hABC n (by omega) (by have := le_trans hhi (min_le_left _ _); omega)
      · -- Boundary case b = 2, c = 2, forcing tri a = m; (a, 2, 2) alone passes m * (m + 2)
        subst hb2
        have hta_eq : tri a = m := by simp [tri_two] at hd1_big hQ_le ⊢; omega
        intro n hlo hhi
        have hQ_eq : tri a + tri 2 + tri 2 = m + 2 := by simp [hta_eq, tri_two]
        have hBmin : Bmin m a 2 2 = (m - 1) * (m + 2) + 3 + (a + 4) := by
          unfold Bmin; rw [hQ_eq]; simp only [tri_two]
        have hmul : (m - 1) * (m + 2) + (m + 2) = m * (m + 2) := by
          have : m - 1 + 1 = m := by omega
          calc (m - 1) * (m + 2) + (m + 2) = (m - 1 + 1) * (m + 2) := by ring
            _ = m * (m + 2) := by rw [this]
        have hn_le_m : n ≤ m * (m + 2) := le_trans hhi (min_le_right _ _)
        exact covers_tri_window' m a 2 2 (Bmin m a 2 2) n (by omega) rfl hlo (by omega)

private theorem covers_upto_Q_ext (m : ℕ) (hm : 5 ≤ m) :
    ∀ k : ℕ, 3 + k ≤ m + 2 →
      ∃ a b c : ℕ, Canonical a b c ∧ tri a + tri b + tri c = 3 + k ∧
        ∀ n, n ≤ min (Bmax m a b c + (m - 3)) (m * (m + 2)) → Conjecture4At m n := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨3, 0, 0, ⟨by omega, by omega, by omega, by omega, by omega⟩, by simp [tri_three, tri_zero], ?_⟩
    intro n hn
    by_cases hbase : n ≤ 3 * m + 3
    · exact conjecture4_le_three_mul_add_three m n (by omega) hbase
    · have hBmin : Bmin m 3 0 0 = 3 * m := by simp [Bmin, tri_three, tri_zero]; omega
      exact canonical_covers_of_spread_le m 3 0 0 (by omega)
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp [tri_three, tri_zero]; omega)
        n (by omega) (le_trans hn (min_le_left _ _))
  | succ k ih =>
    intro hk
    obtain ⟨a, b, c, hcan, hQ, hcov⟩ := ih (by omega)
    obtain ⟨a', b', c', hcan', hQ', hns'⟩ := gauss_eureka_nonskew (3 + (k + 1)) (by omega)
    have hQ'' : tri a' + tri b' + tri c' = 3 + (k + 1) := hQ'.symm
    refine ⟨a', b', c', hcan', hQ'', ?_⟩
    intro n hn
    have hov := eureka_step_overlap m a b c a' b' c' (by omega) hcan hcan' (by omega) (by omega)
    by_cases hprev : n ≤ Bmax m a b c + (m - 3)
    · exact hcov n (le_min hprev (le_trans hn (min_le_right _ _)))
    · exact canonical_covers_upto_m_add_two m a' b' c' hm hcan' hns' (by omega) n (by omega) hn

/-- **Beyond-Quadratic Theorem for `conjecture4`**:
`OeisA160324.conjecture4` holds unconditionally for ALL `m > 2` and ALL `n ≤ m * (m + 2)`,
strictly extending Phase 2's `m * (m + 1)` bound. -/
theorem conjecture4_beyond_quadratic (m n : ℕ) (hm : 2 < m) (hn : n ≤ m * (m + 2)) :
    Conjecture4At m n := by
  by_cases hm3 : m = 3
  · subst hm3; exact conjecture4_m3_le_40 n (by omega)
  by_cases hm4 : m = 4
  · subst hm4; exact conjecture4_m4_le_40 n (by omega)
  have hm5 : 5 ≤ m := by omega
  obtain ⟨a, b, c, hcan, hQ, hcov⟩ := covers_upto_Q_ext m hm5 (m - 1) (by omega)
  have hQ_eq : tri a + tri b + tri c = m + 2 := by omega
  apply hcov n
  refine le_min ?_ hn
  have hBmax_ge : m * (m + 2) ≤ Bmax m a b c + (m - 3) := by
    unfold Bmax
    rw [hQ_eq]
    have hmul : (m - 1) * (m + 2) + (m + 2) = m * (m + 2) := by
      have : m - 1 + 1 = m := by omega
      calc (m - 1) * (m + 2) + (m + 2) = (m - 1 + 1) * (m + 2) := by ring
        _ = m * (m + 2) := by rw [this]
    have ha_ge2 : 2 ≤ a := by
      by_contra hlt; push Not at hlt
      have : a ≤ 1 := by omega
      have hb : b ≤ 1 := by have := hcan.1; omega
      have hc : c ≤ 1 := by have := hcan.2.1; omega
      have : tri a = 0 := by interval_cases a <;> decide
      have : tri b = 0 := by interval_cases b <;> decide
      have : tri c = 0 := by interval_cases c <;> decide
      omega
    have hta_ge : tri c ≤ tri a := tri_mono' (le_trans hcan.2.1 hcan.1)
    omega
  exact le_trans hn hBmax_ge

/- Part 3: Tightened Overlap & Strict Remainder Budget (`r ≤ m - 4`) -/

/-- `conjecture4` with the stricter remainder budget `r ≤ m - 4` (reserving 1 unit of slack
to absorb a 4th polygonal summand `p_{m+4}(x3)` in `conjecture2`). -/
def Conjecture4TightAt (m n : ℕ) : Prop :=
  ∃ x1 x2 x3 r : ℕ, r ≤ m - 4 ∧
    n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 + r

private lemma covers_tight_tri (m x1 x2 x3 v n : ℕ) (hm : 1 ≤ m)
    (hv : (m - 1) * (tri x1 + tri x2 + tri x3) + (tri x2 + 2 * tri x3) + (x1 + x2 + x3) = v)
    (hlo : v ≤ n) (hhi : n ≤ v + (m - 4)) :
    Conjecture4TightAt m n := by
  have heq : polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 + polygonalNumber (m + 3) x3 = v := by
    rw [three_polygonal_decomp m x1 x2 x3 hm, hv]
  exact ⟨x1, x2, x3, n - v, by omega, by rw [heq]; omega⟩

private lemma stitch_tight {m lo mid1 mid2 hi : ℕ}
    (h1 : ∀ n, lo ≤ n → n ≤ mid1 + (m - 4) → Conjecture4TightAt m n)
    (h2 : ∀ n, mid2 ≤ n → n ≤ hi + (m - 4) → Conjecture4TightAt m n)
    (hstep : mid2 ≤ mid1 + (m - 3)) (hm : 4 ≤ m) :
    ∀ n, lo ≤ n → n ≤ hi + (m - 4) → Conjecture4TightAt m n := by
  intro n hlo hhi
  by_cases hn : n ≤ mid1 + (m - 4)
  · exact h1 n hlo hn
  · exact h2 n (by omega) hhi

private lemma perm_tight_zero_flips (m c b a : ℕ) (hm : 4 ≤ m) :
    ∀ n,
      (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a) ≤ n →
      n ≤ (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a) + zCount a b c + (m - 4) →
      Conjecture4TightAt m n := by
  let base := (m - 1) * (tri c + tri b + tri a) + (tri b + 2 * tri a) + (c + b + a)
  let bump (k : ℕ) : ℕ := if k = 0 then 1 else k
  have htri_bump : ∀ k : ℕ, tri (bump k) = tri k := by
    intro k; by_cases hk : k = 0 <;> simp [bump, hk, tri]
  have hval_bump : ∀ k : ℕ, bump k = k + (if k = 0 then 1 else 0) := by
    intro k; by_cases hk : k = 0 <;> simp [bump, hk]
  have h0 : ∀ n, base ≤ n → n ≤ base + (m - 4) → Conjecture4TightAt m n :=
    fun n hlo hhi => covers_tight_tri m c b a base n (by omega) rfl hlo hhi
  have h1 : ∀ n, base + (if c = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (m - 4) → Conjecture4TightAt m n :=
    fun n hlo hhi => covers_tight_tri m (bump c) b a (base + (if c = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, hval_bump c]; dsimp only [base]; omega) hlo hhi
  have h2 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (m - 4) → Conjecture4TightAt m n :=
    fun n hlo hhi => covers_tight_tri m (bump c) (bump b) a
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, htri_bump b, hval_bump c, hval_bump b]; dsimp only [base]; omega) hlo hhi
  have h3 : ∀ n, base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) ≤ n →
      n ≤ base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) + (m - 4) →
      Conjecture4TightAt m n :=
    fun n hlo hhi => covers_tight_tri m (bump c) (bump b) (bump a)
      (base + (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0)) n (by omega)
      (by rw [htri_bump c, htri_bump b, htri_bump a, hval_bump c, hval_bump b, hval_bump a]; dsimp only [base]; omega) hlo hhi
  have h01 := stitch_tight h0 h1 (by split_ifs <;> omega) hm
  have h02 := stitch_tight h01 h2 (by split_ifs <;> omega) hm
  have h03 := stitch_tight h02 h3 (by split_ifs <;> omega) hm
  intro n hlo hhi
  have hzc : zCount a b c =
      (if c = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) := by
    unfold zCount; omega
  exact h03 n hlo (by omega)

private lemma canonical_covers_tight_of_spread_le (m a b c : ℕ) (hm : 4 ≤ m)
    (hcan : Canonical a b c) (hspread : tri a - tri c ≤ m - 3) :
    ∀ n, Bmin m a b c ≤ n → n ≤ Bmax m a b c + (m - 4) → Conjecture4TightAt m n := by
  have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono' hcan.2.1, tri_mono' hcan.1⟩
  let Q := tri a + tri b + tri c
  let S := a + b + c
  have h_abc : ∀ n, (m - 1) * Q + (tri b + 2 * tri c) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri c) + S + (m - 4) → Conjecture4TightAt m n :=
    fun n hlo hhi => covers_tight_tri m a b c _ n (by omega) rfl hlo hhi
  have h_acb : ∀ n, (m - 1) * Q + (tri c + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri c + 2 * tri b) + S + (m - 4) → Conjecture4TightAt m n :=
    fun n hlo hhi => covers_tight_tri m a c b _ n (by omega) (by
      have h1 : tri a + tri c + tri b = Q := by omega
      have h2 : a + c + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cab : ∀ n, (m - 1) * Q + (tri a + 2 * tri b) + S ≤ n →
      n ≤ (m - 1) * Q + (tri a + 2 * tri b) + S + (m - 4) → Conjecture4TightAt m n :=
    fun n hlo hhi => covers_tight_tri m c a b _ n (by omega) (by
      have h1 : tri c + tri a + tri b = Q := by omega
      have h2 : c + a + b = S := by omega
      rw [h1, h2]) hlo hhi
  have h_cba : ∀ n, (m - 1) * Q + (tri b + 2 * tri a) + S ≤ n →
      n ≤ (m - 1) * Q + (tri b + 2 * tri a) + S + zCount a b c + (m - 4) → Conjecture4TightAt m n := by
    intro n hlo hhi
    have h1 : tri c + tri b + tri a = Q := by omega
    have h2 : c + b + a = S := by omega
    exact perm_tight_zero_flips m c b a hm n (by rw [h1, h2]; exact hlo) (by rw [h1, h2]; exact hhi)
  have h12 := stitch_tight h_abc h_acb (by omega) hm
  have h13 := stitch_tight h12 h_cab (by omega) hm
  have h14 := stitch_tight h13 h_cba (by omega) hm
  intro n hlo hhi
  exact h14 n (by simpa [Bmin, Q, S] using hlo) (by simpa [Bmax, Q, S] using hhi)

private lemma f_sq_lower' (a b c : ℕ) (hcan : Canonical a b c) :
    let Q : ℤ := (tri a : ℤ) + (tri b : ℤ) + (tri c : ℤ)
    let f : ℤ := ((tri a : ℤ) - (tri c : ℤ)) + (a + b + c : ℤ) + (zCount a b c : ℤ)
    24 * Q + 9 ≤ (2 * f - 3) ^ 2 := by
  dsimp only
  have h1 := two_mul_tri_int' a
  have h2 := two_mul_tri_int' b
  have h3 := two_mul_tri_int' c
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

private lemma g_sq_upper' (a b c : ℕ) :
    let Q : ℤ := (tri a : ℤ) + (tri b : ℤ) + (tri c : ℤ)
    let S : ℤ := (a : ℤ) + (b : ℤ) + (c : ℤ)
    (2 * S - 3) ^ 2 ≤ 24 * Q + 9 := by
  dsimp only
  have h1 := two_mul_tri_int' a
  have h2 := two_mul_tri_int' b
  have h3 := two_mul_tri_int' c
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((a : ℤ) - c)]

private def checkSmallOverlapTight (a b c a' b' c' : Fin 5) : Bool :=
  let ta := tri a.val; let tb := tri b.val; let tc := tri c.val
  let ta' := tri a'.val; let tb' := tri b'.val; let tc' := tri c'.val
  let okCan := b.val ≤ a.val && c.val ≤ b.val && a.val != 1 && b.val != 1 && c.val != 1
  let okCan' := b'.val ≤ a'.val && c'.val ≤ b'.val && a'.val != 1 && b'.val != 1 && c'.val != 1
  let q := ta + tb + tc
  let q' := ta' + tb' + tc'
  if okCan && okCan' && 3 ≤ q && q ≤ 8 && q' == q + 1 then
    decide (a'.val + b'.val + c'.val + 3 ≤
      (ta' - tc') + (ta - tc) + (a.val + b.val + c.val) + zCount a.val b.val c.val)
  else true

private lemma small_overlap_tight_all :
    ∀ a b c a' b' c' : Fin 5, checkSmallOverlapTight a b c a' b' c' = true := by
  decide

private lemma caseA_S_bound' {a a' : ℕ} (ha'4 : 4 ≤ a')
    (hta : (2 : ℤ) * (tri a : ℤ) = (a : ℤ) * ((a : ℤ) - 1))
    (hta' : (2 : ℤ) * (tri a' : ℤ) = (a' : ℤ) * ((a' : ℤ) - 1))
    (heq : (tri a : ℤ) = 3 * (tri a' : ℤ) - 1)
    (hale : a ≤ a' + 2) : False := by
  have hk : (4 : ℤ) ≤ a' := by omega
  have hal : (a : ℤ) ≤ (a' : ℤ) + 2 := by omega
  nlinarith

private lemma caseB_bound' {Q S' f : ℤ}
    (hS'6 : 6 ≤ S')
    (hfsq : 24 * Q + 9 ≤ (2 * f - 3) ^ 2)
    (hgsq : (2 * S' - 3) ^ 2 ≤ 24 * (Q + 1) + 9)
    (hf_nn : 0 ≤ 2 * f - 3) : S' ≤ f := by
  have hlt : (2 * S' - 5) ^ 2 < (2 * f - 3) ^ 2 := by nlinarith
  by_contra h
  have hle : 2 * f - 3 ≤ 2 * S' - 5 := by omega
  have hsq : (2 * f - 3) ^ 2 ≤ (2 * S' - 5) ^ 2 := by nlinarith
  linarith

/-- **Tightened Cross-Level Overlap Theorem**: for all `m ≥ 4`, all `Q ≥ 3`, and ANY canonical
triples `(a, b, c)` summing to `Q` and `(a', b', c')` summing to `Q + 1`,
`Bmin m a' b' c' ≤ Bmax m a b c + (m - 3)`. -/
theorem eureka_step_overlap_tight (m a b c a' b' c' : ℕ) (hm : 4 ≤ m)
    (hcan : Canonical a b c) (hcan' : Canonical a' b' c')
    (hQ_ge : 3 ≤ tri a + tri b + tri c)
    (hstep : tri a' + tri b' + tri c' = tri a + tri b + tri c + 1) :
    Bmin m a' b' c' ≤ Bmax m a b c + (m - 3) := by
  set Q := tri a + tri b + tri c
  have hkey : (tri b' + 2 * tri c' + a' + b' + c' + 2) ≤
      (tri b + 2 * tri a + a + b + c + zCount a b c) := by
    have hta_ge : tri c ≤ tri a := tri_mono' (le_trans hcan.2.1 hcan.1)
    have hta'_ge : tri c' ≤ tri a' := tri_mono' (le_trans hcan'.2.1 hcan'.1)
    suffices hsuf : a' + b' + c' + 3 ≤
        (tri a' - tri c') + (tri a - tri c) + (a + b + c) + zCount a b c by omega
    by_cases hQ_small : Q ≤ 8
    · have hle4 : ∀ x : ℕ, tri x ≤ 9 → x < 5 := by
        intro x hx; have := two_mul_tri x; by_contra hge; push Not at hge
        have : 20 ≤ x * (x - 1) := Nat.mul_le_mul hge (show 4 ≤ x - 1 by omega); omega
      have hchk := small_overlap_tight_all
        ⟨a, hle4 a (by omega)⟩ ⟨b, hle4 b (by omega)⟩ ⟨c, hle4 c (by omega)⟩
        ⟨a', hle4 a' (by omega)⟩ ⟨b', hle4 b' (by omega)⟩ ⟨c', hle4 c' (by omega)⟩
      rcases hcan with ⟨hba, hcb, ha1, hb1, hc1⟩
      rcases hcan' with ⟨hba', hcb', ha'1, hb'1, hc'1⟩
      simpa [checkSmallOverlapTight, Q, hba, hcb, ha1, hb1, hc1, hba', hcb', ha'1, hb'1, hc'1,
        hQ_ge, hQ_small, hstep] using hchk
    · have hQ9 : (9 : ℤ) ≤ Q := by omega
      let f : ℤ := ((tri a : ℤ) - (tri c : ℤ)) + ((a : ℤ) + b + c) + (zCount a b c : ℤ)
      have hfsq : 24 * (Q : ℤ) + 9 ≤ (2 * f - 3) ^ 2 := f_sq_lower' a b c hcan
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
          have h1 := tri_mono' (show a' ≤ 3 by omega)
          simp only [tri_three] at h1; omega
        have hstep_pred : tri a' = tri (a' - 1) + (a' - 1) := by
          have h := tri_succ' (a' - 1)
          have hnat : a' - 1 + 1 = a' := by omega
          rw [hnat] at h; exact h
        have ha_ge : a' + 1 ≤ a := by
          by_contra hlt; push Not at hlt
          have h1 : tri a ≤ tri a' := tri_mono' (by omega)
          have hb_le : b ≤ a' := by have := hcan.1; omega
          have hc_le : c ≤ a' := by have := hcan.2.1; omega
          by_cases hba_eq : b = a'
          · have hb_eq : tri b = tri a' := by rw [hba_eq]
            have ha_ge_b : tri a' ≤ tri a := by rw [← hb_eq]; exact tri_mono' hcan.1
            have hc_lt : c ≤ a' - 1 := by
              by_contra hcge; push Not at hcge
              have h3 : tri a' ≤ tri c := tri_mono' (by omega)
              omega
            have h2 := tri_mono' hc_lt; omega
          · have hb_lt : b ≤ a' - 1 := by omega
            have hc_lt : c ≤ a' - 1 := by have := hcan.2.1; omega
            have h2 := tri_mono' hb_lt
            have h3 := tri_mono' hc_lt; omega
        have hc_le : c ≤ a' - 1 := by
          by_contra hgt; push Not at hgt
          have h1 := tri_mono' ha_ge
          have h2 := tri_mono' (show a' ≤ b by have := hcan.2.1; omega)
          have h3 : tri a' ≤ tri c := tri_mono' (by omega)
          have hstep_t := tri_succ' a'; omega
        have hd_ge : 2 * a' - 1 ≤ tri a - tri c := by
          have h1 := tri_mono' ha_ge
          have h2 := tri_mono' hc_le
          have hs1 := tri_succ' a'; omega
        have hSz_ge : a' + 4 ≤ a + b + c + zCount a b c := by
          by_cases hc0 : c = 0
          · by_cases hb0 : b = 0
            · have hz : zCount a b c = 2 := by
                have ha0 : a ≠ 0 := by omega
                simp [zCount, ha0, hb0, hc0]
              have hta_eq : (tri a : ℤ) = 3 * (tri a' : ℤ) - 1 := by
                have : tri a = 3 * tri a' - 1 := by
                  have hq := hQ_3; rw [hb0, hc0, tri_zero] at hq; omega
                omega
              have ha_ge3 : a' + 3 ≤ a := by
                by_contra hlt; push Not at hlt
                exact caseA_S_bound' ha'_ge4 (two_mul_tri_int' a) (two_mul_tri_int' a') hta_eq (by omega)
              omega
            · have hb2 : 2 ≤ b := by have := hcan.2.2.2.1; omega
              have hz : zCount a b c = 1 := by
                have ha0 : a ≠ 0 := by omega
                simp [zCount, ha0, hb0, hc0]
              omega
          · have hc2 : 2 ≤ c := by have := hcan.2.2.2.2; omega
            have hb2 : 2 ≤ b := by have := hcan.2.1; omega
            omega
        omega
      · have hlt' : c' < a' := by have := hcan'.1; have := hcan'.2.1; omega
        have ha'_ge4 : 4 ≤ a' := by
          by_contra hlt; push Not at hlt
          have h1 := tri_mono' (show a' ≤ 3 by omega)
          have h2 := tri_mono' (show b' ≤ 3 by have := hcan'.1; omega)
          have h3 := tri_mono' (show c' ≤ 3 by omega)
          simp only [tri_three] at h1 h2 h3; omega
        have hd'_ge3 : 3 ≤ tri a' - tri c' := by
          have h1 := tri_mono' (show c' ≤ a' - 1 by omega)
          have hst := tri_succ' (a' - 1)
          have hnat : a' - 1 + 1 = a' := by omega
          rw [hnat] at hst; omega
        have hgsq : (2 * ((a' : ℤ) + b' + c') - 3) ^ 2 ≤ 24 * ((Q : ℤ) + 1) + 9 := by
          have h := g_sq_upper' a' b' c'
          have hQ1 : (tri a' : ℤ) + (tri b' : ℤ) + (tri c' : ℤ) = (Q : ℤ) + 1 := by
            exact_mod_cast hstep
          simpa [hQ1] using h
        by_cases hS6 : (6 : ℤ) ≤ (a' : ℤ) + b' + c'
        · have hf_ge_S' : ((a' : ℤ) + b' + c') ≤ f := caseB_bound' hS6 hfsq hgsq hf_nn
          omega
        · -- When S' ≤ 5, since a' ≥ 4 and b', c' ≠ 1, we must have b' = c' = 0 and a' = 5
          have hb'0 : b' = 0 := by have := hcan'.2.2.2.1; omega
          have hc'0 : c' = 0 := by have := hcan'.2.1; omega
          have hta'_le : tri a' ≤ 10 := by
            have := tri_mono' (show a' ≤ 5 by omega)
            simpa [show tri 5 = 10 by decide] using this
          have hta'Q : tri a' = Q + 1 := by rw [hb'0, hc'0, tri_zero] at hstep; omega
          have ha'5 : a' = 5 := by
            by_contra hne
            have hle4 : a' ≤ 4 := by omega
            have := tri_mono' hle4
            simp [show tri 4 = 6 by decide] at this; omega
          subst ha'5 hb'0 hc'0
          simp [show tri 5 = 10 by decide, tri_zero] at hta'Q ⊢
          omega
  unfold Bmin Bmax
  have hstep_m : (m - 1) * (tri a' + tri b' + tri c') = (m - 1) * (tri a + tri b + tri c) + (m - 1) := by
    rw [hstep, mul_add, mul_one]
  omega

private theorem canonical_covers_tight_upto_m (m a b c : ℕ) (hm : 5 ≤ m)
    (hcan : Canonical a b c) (hns : ¬ (b = 0 ∧ c = 0))
    (hQ_le : tri a + tri b + tri c ≤ m) :
    ∀ n, Bmin m a b c ≤ n → n ≤ Bmax m a b c + (m - 4) → Conjecture4TightAt m n := by
  by_cases hspread : tri a - tri c ≤ m - 3
  · exact canonical_covers_tight_of_spread_le m a b c (by omega) hcan hspread
  · have hta : tri c ≤ tri b ∧ tri b ≤ tri a := ⟨tri_mono' hcan.2.1, tri_mono' hcan.1⟩
    have htb_tc : tri b + 2 * tri c ≤ 2 := by omega
    have htb_le2 : tri b ≤ 2 := by omega
    have hb2 : b = 2 := by
      have h1 := hcan.2.2.2.1
      have h2 : b ≠ 0 := by intro hb0; have := hcan.2.1; omega
      by_contra hne; have : 3 ≤ b := by omega
      have := tri_mono' this; simp [tri_three] at this; omega
    have hc0 : c = 0 := by
      have hcb : c ≤ 2 := by have := hcan.2.1; omega
      have hc1 := hcan.2.2.2.2
      by_contra hne
      have hc2 : c = 2 := by omega
      subst hb2 hc2; simp [tri_two] at htb_tc
    subst hb2 hc0
    have hta_lo : m - 2 ≤ tri a := by
      have ht0 : tri 0 = 0 := rfl
      omega
    have hta_hi : tri a ≤ m - 1 := by
      have ht2 : tri 2 = 1 := rfl
      have ht0 : tri 0 = 0 := rfl
      omega
    have ha_ne0 : a ≠ 0 := by intro h0; subst h0; simp [tri_zero] at hta_lo; omega
    let Q := tri a + 1
    have hq_eq : tri a + tri 2 + tri 0 = Q := by rw [tri_two, tri_zero]
    let base0 := (m - 1) * Q + a + 2
    have h1 : ∀ n, base0 + 1 ≤ n → n ≤ base0 + 1 + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m a 2 0 _ n (by omega)
        (by rw [hq_eq]; simp only [base0, tri_two, tri_zero]; omega) hlo hhi
    have h2 : ∀ n, base0 + 2 ≤ n → n ≤ base0 + 2 + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m a 2 1 _ n (by omega)
        (by have hq : tri a + tri 2 + tri 1 = Q := by rw [tri_two, tri_one]
            rw [hq]; simp only [base0, tri_two, tri_one]; omega) hlo hhi
    have h3 : ∀ n, base0 + 3 ≤ n → n ≤ base0 + 3 + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m a 1 2 _ n (by omega)
        (by have hq : tri a + tri 1 + tri 2 = Q := by rw [tri_one, tri_two]
            rw [hq]; simp only [base0, tri_one, tri_two]; omega) hlo hhi
    have h4 : ∀ n, base0 + tri a ≤ n → n ≤ base0 + tri a + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m 2 a 0 _ n (by omega)
        (by have hq : tri 2 + tri a + tri 0 = Q := by rw [tri_two, tri_zero]; omega
            rw [hq]; simp only [base0, tri_zero]; omega) hlo hhi
    have h5 : ∀ n, base0 + tri a + 1 ≤ n → n ≤ base0 + tri a + 1 + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m 2 a 1 _ n (by omega)
        (by have hq : tri 2 + tri a + tri 1 = Q := by rw [tri_two, tri_one]; omega
            rw [hq]; simp only [base0, tri_one]; omega) hlo hhi
    have h6' : ∀ n, base0 + tri a + 3 ≤ n → n ≤ base0 + tri a + 3 + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m 1 a 2 _ n (by omega)
        (by have hq : tri 1 + tri a + tri 2 = Q := by rw [tri_one, tri_two]; omega
            rw [hq]; simp only [base0, tri_two]; omega) hlo hhi
    have h7 : ∀ n, base0 + 2 * tri a ≤ n → n ≤ base0 + 2 * tri a + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m 2 0 a _ n (by omega)
        (by have hq : tri 2 + tri 0 + tri a = Q := by rw [tri_two, tri_zero]; omega
            rw [hq]; simp only [base0, tri_zero]; omega) hlo hhi
    have h8 : ∀ n, base0 + 2 * tri a + 1 ≤ n → n ≤ base0 + 2 * tri a + 1 + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m 2 1 a _ n (by omega)
        (by have hq : tri 2 + tri 1 + tri a = Q := by rw [tri_two, tri_one]; omega
            rw [hq]; simp only [base0, tri_one]; omega) hlo hhi
    have h9 : ∀ n, base0 + 2 * tri a + 2 ≤ n → n ≤ base0 + 2 * tri a + 2 + (m - 4) → Conjecture4TightAt m n :=
      fun n hlo hhi => covers_tight_tri m 1 2 a _ n (by omega)
        (by have hq : tri 1 + tri 2 + tri a = Q := by rw [tri_one, tri_two]; omega
            rw [hq]; simp only [base0, tri_two]; omega) hlo hhi
    have hA := stitch_tight (stitch_tight h1 h2 (by omega) (by omega)) h3 (by omega) (by omega)
    have hB := stitch_tight (stitch_tight h4 h5 (by omega) (by omega)) h6' (by omega) (by omega)
    have hC := stitch_tight (stitch_tight h7 h8 (by omega) (by omega)) h9 (by omega) (by omega)
    have hABC := stitch_tight (stitch_tight hA hB (by omega) (by omega)) hC (by omega) (by omega)
    intro n hlo hhi
    have hBmin : Bmin m a 2 0 = base0 + 1 := by
      unfold Bmin; rw [hq_eq]; simp only [base0, tri_two, tri_zero]; omega
    have hBmax : Bmax m a 2 0 = base0 + 2 * tri a + 2 := by
      unfold Bmax; rw [hq_eq]; simp [base0, zCount, tri_two, ha_ne0]; omega
    exact hABC n (by omega) (by omega)

private theorem covers_tight_upto_Q (m : ℕ) (hm : 6 ≤ m) :
    ∀ k : ℕ, 3 + k ≤ m →
      ∃ a b c : ℕ, Canonical a b c ∧ tri a + tri b + tri c = 3 + k ∧
        ∀ n, 2 * m + 3 ≤ n → n ≤ Bmax m a b c + (m - 4) → Conjecture4TightAt m n := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨3, 0, 0, ⟨by omega, by omega, by omega, by omega, by omega⟩, by simp [tri_three, tri_zero], ?_⟩
    intro n hlo hhi
    by_cases hbase : n ≤ 3 * m + 2
    · have hQ2 := canonical_covers_tight_of_spread_le m 2 2 0 (by omega)
        ⟨le_rfl, by omega, by omega, by omega, by omega⟩ (by simp [tri_zero, tri_two]; omega)
      exact hQ2 n (by simp [Bmin, tri_zero, tri_two]; omega)
        (by simp [Bmax, zCount, tri_zero, tri_two]; omega)
    · have hBmin : Bmin m 3 0 0 = 3 * m := by simp [Bmin, tri_three, tri_zero]; omega
      exact canonical_covers_tight_of_spread_le m 3 0 0 (by omega)
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp [tri_three, tri_zero]; omega)
        n (by omega) hhi
  | succ k ih =>
    intro hk
    obtain ⟨a, b, c, hcan, hQ, hcov⟩ := ih (by omega)
    obtain ⟨a', b', c', hcan', hQ', hns'⟩ := gauss_eureka_nonskew (3 + (k + 1)) (by omega)
    have hQ'' : tri a' + tri b' + tri c' = 3 + (k + 1) := hQ'.symm
    refine ⟨a', b', c', hcan', hQ'', ?_⟩
    intro n hlo hhi
    have hov := eureka_step_overlap_tight m a b c a' b' c' (by omega) hcan hcan' (by omega) (by omega)
    by_cases hprev : n ≤ Bmax m a b c + (m - 4)
    · exact hcov n hlo hprev
    · exact canonical_covers_tight_upto_m m a' b' c' (by omega) hcan' hns' (by omega) n (by omega) hhi

/-- **Tightened `conjecture4` Interval (`r ≤ m - 4`)**: for all `m ≥ 5` and all
`n ∈ [2m + 3, m * (m - 1)]`, `Conjecture4TightAt m n` holds. -/
theorem conjecture4_tight_interval (m n : ℕ) (hm : 5 ≤ m)
    (hlo : 2 * m + 3 ≤ n) (hhi : n ≤ m * (m - 1)) :
    Conjecture4TightAt m n := by
  by_cases hm5 : m = 5
  · subst hm5
    interval_cases n
    · exact ⟨2, 2, 0, 0, by omega, by decide⟩
    · exact ⟨2, 2, 1, 0, by omega, by decide⟩
    · exact ⟨3, 0, 0, 0, by omega, by decide⟩
    · exact ⟨3, 1, 0, 0, by omega, by decide⟩
    · exact ⟨3, 1, 1, 0, by omega, by decide⟩
    · exact ⟨0, 3, 0, 0, by omega, by decide⟩
    · exact ⟨0, 3, 1, 0, by omega, by decide⟩
    · exact ⟨1, 3, 1, 0, by omega, by decide⟩
  · have hm6 : 6 ≤ m := by omega
    obtain ⟨a, b, c, hcan, hQ, hcov⟩ := covers_tight_upto_Q m hm6 (m - 3) (by omega)
    have hQ_eq : tri a + tri b + tri c = m := by omega
    apply hcov n hlo
    have hBmax_ge : m * (m - 1) ≤ Bmax m a b c + (m - 4) := by
      unfold Bmax; rw [hQ_eq]
      have hmul : (m - 1) * m = m * (m - 1) := Nat.mul_comm _ _
      have hta_ge : tri c ≤ tri a := tri_mono' (le_trans hcan.2.1 hcan.1)
      omega
    exact le_trans hhi hBmax_ge

/- Part 4: Unconditional Cubic Regime (`Ω(m³)`) for `conjecture2` -/

/-- Reserving the 4th polygonal summand `p_{m+4}(x3)` converts any `Conjecture4TightAt m n'`
into `Conjecture2At m (p_{m+4}(x3) + n')`. -/
lemma conjecture2At_of_add_fourth (m x3 n' : ℕ) (hm : 5 ≤ m) (h : Conjecture4TightAt m n') :
    Conjecture2At m (polygonalNumber (m + 4) x3 + n') := by
  rcases h with ⟨x1, x2, x2', r, hr, hn'⟩
  let g : ℕ → ℕ := fun k =>
    if k = 0 then x1
    else if k = 1 then x2
    else if k = 2 then x2'
    else if k = 3 then x3
    else if k < 4 + r then 1
    else 0
  let f : ℕ → ℕ := fun k => polygonalNumber (m + k + 1) (g k)
  refine ⟨fun i => g i.val, ?_⟩
  have hsum : (∑ i : Fin m, polygonalNumber (m + (i : ℕ) + 1) (g i.val)) =
      ∑ k ∈ Finset.range m, f k := Fin.sum_univ_eq_sum_range f m
  rw [hsum]
  have hm_split : m = 4 + r + (m - 4 - r) := by omega
  conv_rhs => rw [hm_split, Finset.sum_range_add, Finset.sum_range_add]
  have h0123 : ∑ k ∈ Finset.range 4, f k =
      polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 +
      polygonalNumber (m + 3) x2' + polygonalNumber (m + 4) x3 := by
    simp [Finset.sum_range_succ, f, g]
  have hr_sum : ∑ k ∈ Finset.range r, f (4 + k) = r := by
    calc
      ∑ k ∈ Finset.range r, f (4 + k)
          = ∑ _k ∈ Finset.range r, 1 := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk_lt : k < r := Finset.mem_range.mp hk
            simp [f, g, show 4 + k ≠ 1 by omega, show 4 + k ≠ 2 by omega,
              show 4 + k ≠ 3 by omega, show 4 + k < 4 + r by omega]
      _ = r := by simp
  have h0_sum : ∑ k ∈ Finset.range (m - 4 - r), f (4 + r + k) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k _hk
    simp [f, g, show 4 + r + k ≠ 1 by omega, show 4 + r + k ≠ 2 by omega,
      show 4 + r + k ≠ 3 by omega, show ¬ (4 + r + k < 4 + r) by omega]
  rw [h0123, hr_sum, h0_sum, add_zero]
  omega

private lemma poly_step (k x : ℕ) (_hk : 2 ≤ k) :
    polygonalNumber k (x + 1) = polygonalNumber k x + (k - 2) * x + 1 := by
  simp only [polygonalNumber_eq_tri, tri_succ']; ring

/-- **Exact Cubic-Degree Theorem for `conjecture2`**:
`OeisA160324.conjecture2` holds unconditionally for ALL `m > 2` and ALL
`n ≤ max (m * (m + 1)) (p_{m+4}(m - 4) + m * (m - 1))`. -/
theorem conjecture2_cubic_exact (m n : ℕ) (hm : 2 < m)
    (hn : n ≤ max (m * (m + 1)) (polygonalNumber (m + 4) (m - 4) + m * (m - 1))) :
    Conjecture2At m n := by
  by_cases hq : n ≤ m * (m + 1)
  · exact conjecture2_quadratic m n hm hq
  · have hn_hi : n ≤ polygonalNumber (m + 4) (m - 4) + m * (m - 1) := by omega
    have hm6 : 6 ≤ m := by
      by_contra hlt; push Not at hlt
      interval_cases m <;> (simp [polygonalNumber] at hn_hi hq; omega)
    let P : ℕ → Prop := fun x => polygonalNumber (m + 4) x + (2 * m + 3) ≤ n
    have hP0 : P 0 := by
      dsimp only [P]; simp only [polygonalNumber_zero, zero_add]
      have : 2 * m + 3 ≤ m * (m + 1) := by nlinarith
      omega
    let x3 := Nat.findGreatest P (m - 4)
    have hPx3 : P x3 := Nat.findGreatest_spec (Nat.zero_le (m - 4)) hP0
    have hx3_le : x3 ≤ m - 4 := Nat.findGreatest_le (m - 4)
    have hrem_lo : 2 * m + 3 ≤ n - polygonalNumber (m + 4) x3 := by
      dsimp only [P] at hPx3; omega
    have hrem_hi : n - polygonalNumber (m + 4) x3 ≤ m * (m - 1) := by
      by_cases htop : x3 = m - 4
      · rw [htop] at hrem_lo ⊢; omega
      · have hsucc_le : x3 + 1 ≤ m - 4 := by omega
        have hnot : ¬ P (x3 + 1) := Nat.findGreatest_is_greatest (by omega) hsucc_le
        dsimp only [P] at hnot
        have hst := poly_step (m + 4) x3 (by omega)
        have hstep_b : (m + 4 - 2) * x3 + 1 + (2 * m + 3) ≤ m * (m - 1) := by
          have hx3_bound : x3 ≤ m - 5 := by omega
          have hm42 : m + 4 - 2 = m + 2 := by omega
          rw [hm42]
          have hz : ((m + 2) * x3 + 1 + (2 * m + 3) : ℤ) ≤ ((m * (m - 1) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]
            push_cast
            have hx_z : (x3 : ℤ) ≤ (m : ℤ) - 5 := by omega
            have hm_z : (6 : ℤ) ≤ m := by omega
            nlinarith
          exact_mod_cast hz
        omega
    have htight := conjecture4_tight_interval m (n - polygonalNumber (m + 4) x3) (by omega) hrem_lo hrem_hi
    have hres := conjecture2At_of_add_fourth m x3 (n - polygonalNumber (m + 4) x3) (by omega) htight
    have heq : polygonalNumber (m + 4) x3 + (n - polygonalNumber (m + 4) x3) = n := by
      dsimp only [P] at hPx3; omega
    rwa [heq] at hres

/-- **Clean Cubic Corollary (`Ω(m³)`) for `conjecture2`**:
For all `m ≥ 12` and all `n ≤ m ^ 3 / 4`, `OeisA160324.conjecture2` holds unconditionally. -/
theorem conjecture2_cubic (m n : ℕ) (hm : 12 ≤ m) (hn : n ≤ m ^ 3 / 4) :
    Conjecture2At m n := by
  apply conjecture2_cubic_exact m n (by omega)
  refine le_trans hn (le_trans ?_ (le_max_right _ _))
  have h2t : 2 * tri (m - 4) = (m - 4) * (m - 5) := by
    have h := two_mul_tri (m - 4)
    have : m - 4 - 1 = m - 5 := by omega
    rwa [this] at h
  have hpoly : polygonalNumber (m + 4) (m - 4) = (m + 2) * tri (m - 4) + (m - 4) := by
    rw [polygonalNumber_eq_tri]
    have : m + 4 - 2 = m + 2 := by omega
    rw [this]
  rw [hpoly]
  have hz : (m : ℤ) ^ 3 ≤ 4 * (((m + 2) * tri (m - 4) + (m - 4) + m * (m - 1) : ℕ) : ℤ) := by
    have ht_z : (2 : ℤ) * (tri (m - 4) : ℤ) = ((m : ℤ) - 4) * ((m : ℤ) - 5) := by
      have hc : ((2 * tri (m - 4) : ℕ) : ℤ) = (((m - 4) * (m - 5) : ℕ) : ℤ) := by exact_mod_cast h2t
      push_cast [Nat.cast_sub (by omega : 4 ≤ m), Nat.cast_sub (by omega : 5 ≤ m)] at hc
      exact hc
    push_cast [Nat.cast_sub (by omega : 4 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]
    have hm_z : (12 : ℤ) ≤ m := by omega
    nlinarith
  have hnat : m ^ 3 ≤ 4 * ((m + 2) * tri (m - 4) + (m - 4) + m * (m - 1)) := by exact_mod_cast hz
  omega

/- Part 5: Explicit Unbounded (`n → ∞`) Infinite Families -/

/-- For every `m > 2` and every `k : ℕ`, the entire interval
`[3 * m * tri k + 3k, 3 * m * tri k + 3k + (m - 3)]` satisfies `Conjecture4At m n`. -/
theorem conjecture4_infinite_bands (m k n : ℕ) (hm : 2 < m)
    (hlo : 3 * m * tri k + 3 * k ≤ n)
    (hhi : n ≤ 3 * m * tri k + 3 * k + (m - 3)) :
    Conjecture4At m n :=
  covers_tri_window' m k k k (3 * m * tri k + 3 * k) n (by omega)
    (by
      have hm1 : (m - 1) * 3 + 3 = 3 * m := by omega
      calc (m - 1) * (tri k + tri k + tri k) + (tri k + 2 * tri k) + (k + k + k)
          = ((m - 1) * 3 + 3) * tri k + 3 * k := by ring
        _ = 3 * m * tri k + 3 * k := by rw [hm1]) hlo hhi

/-- Corollary: `Conjecture2At m n` holds across the same unbounded family of bands. -/
theorem conjecture2_infinite_bands (m k n : ℕ) (hm : 2 < m)
    (hlo : 3 * m * tri k + 3 * k ≤ n)
    (hhi : n ≤ 3 * m * tri k + 3 * k + (m - 3)) :
    Conjecture2At m n :=
  conjecture2At_of_conjecture4At m n hm (conjecture4_infinite_bands m k n hm hlo hhi)

/-- For every `m > 2`, `Conjecture4At m n` holds for arbitrarily large `n`. -/
theorem conjecture4_unbounded (m N : ℕ) (hm : 2 < m) :
    ∃ n ≥ N, Conjecture4At m n := by
  refine ⟨3 * m * tri N + 3 * N, by omega, ?_⟩
  exact conjecture4_infinite_bands m N (3 * m * tri N + 3 * N) hm le_rfl (by omega)

/-- For every `m > 2`, `Conjecture2At m n` holds for arbitrarily large `n`. -/
theorem conjecture2_unbounded (m N : ℕ) (hm : 2 < m) :
    ∃ n ≥ N, Conjecture2At m n := by
  obtain ⟨n, hge, h4⟩ := conjecture4_unbounded m N hm
  exact ⟨n, hge, conjecture2At_of_conjecture4At m n hm h4⟩

/-- Exact zero-remainder `m = 3` infinite family: `9 * k^2 + 1 = p_4(k+1) + p_5(0) + p_6(2k)`. -/
theorem conjecture4_m3_nine_mul_sq_add_one (k : ℕ) :
    Conjecture4At 3 (9 * k ^ 2 + 1) := by
  refine ⟨k + 1, 0, 2 * k, 0, by omega, ?_⟩
  have h1 := two_mul_tri_int' (k + 1)
  have h2 := two_mul_tri_int' (2 * k)
  push_cast at h1 h2
  simp only [polygonalNumber_eq_tri, tri_zero, add_zero]
  have hz : ((9 * k ^ 2 + 1 : ℕ) : ℤ) =
      (((3 + 1 - 2) * tri (k + 1) + (k + 1) + ((3 + 2 - 2) * 0 + 0) +
        ((3 + 3 - 2) * tri (2 * k) + 2 * k) : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast hz

/-- Exact zero-remainder `m = 3` infinite family: `3 * k^2 - k = p_4(k) + p_5(0) + p_6(k)`. -/
theorem conjecture4_m3_three_mul_sq_sub (k : ℕ) :
    Conjecture4At 3 (3 * k ^ 2 - k) := by
  refine ⟨k, 0, k, 0, by omega, ?_⟩
  have h1 := two_mul_tri_int' k
  simp only [polygonalNumber_eq_tri, tri_zero, add_zero]
  have hle : k ≤ 3 * k ^ 2 := by nlinarith
  have hz : ((3 * k ^ 2 - k : ℕ) : ℤ) =
      (((3 + 1 - 2) * tri k + k + ((3 + 2 - 2) * 0 + 0) +
        ((3 + 3 - 2) * tri k + k) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]; push_cast; linarith
  exact_mod_cast hz

/-- Exact zero-remainder `m = 3` diagonal infinite family:
`9 * tri k + 3 * k = p_4(k) + p_5(k) + p_6(k)`. -/
theorem conjecture4_m3_diagonal (k : ℕ) :
    Conjecture4At 3 (9 * tri k + 3 * k) :=
  conjecture4_infinite_bands 3 k (9 * tri k + 3 * k) (by omega)
    (by omega) (by omega)

end OeisA160324
