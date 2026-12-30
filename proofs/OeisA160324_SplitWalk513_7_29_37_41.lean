module

public import OeisA160324_SplitWalk513_K7
public import OeisA160324_SplitWalk513_K29
public import OeisA160324_SplitWalk513_K37
public import OeisA160324_SplitWalk513_K41
public import Mathlib.Data.Rat.Defs

/-!
# Phase 11 (`v10.0`) — `{5, 13}` Split-Prime Same-Sphere Walk with Killers `{7, 29, 37, 41}`

Proves unconditionally (zero `sorry`, zero `native_decide`, zero square-divisor hypothesis,
zero `mod 108` machinery, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):
- `OeisA160324.conjecture5_m3_split_5_13_killers_7_29_37_41`
- `OeisA160324.conjecture1_split_5_13_killers_7_29_37_41`
- `OeisA160324.conjecture2_m3_split_5_13_killers_7_29_37_41`
- `OeisA160324.conjecture1_split_5_13_nat_density` (`37452 / 219965 > 17 / 100 ≈ 17.0263%`)
- `OeisA160324.conjecture1_split_5_13_prime_density` (`15 / 64 = 23.4375%`)
-/

@[expose] public section

namespace OeisA160324

/-- Exact decidable predicate for the `{5, 13} ∩ ({7} ∪ {29} ∪ {37} ∪ {41})` split-prime family
evaluated at `M = 6 * n + 1` (pure `%` / `==` / `||` / `&&`, zero recursion). -/
def isSplit513KillersMod (M : ℕ) : Bool :=
  (M % 5 == 2 || M % 5 == 3) &&
  (M % 13 == 2 || M % 13 == 5 || M % 13 == 6 || M % 13 == 7 || M % 13 == 8 || M % 13 == 11) &&
  ((M % 7 == 3 || M % 7 == 5 || M % 7 == 6) ||
   (M % 29 == 2 || M % 29 == 3 || M % 29 == 8 || M % 29 == 10 || M % 29 == 11 ||
    M % 29 == 12 || M % 29 == 14 || M % 29 == 15 || M % 29 == 17 || M % 29 == 18 ||
    M % 29 == 19 || M % 29 == 21 || M % 29 == 26 || M % 29 == 27) ||
   (M % 37 == 2 || M % 37 == 5 || M % 37 == 6 || M % 37 == 8 || M % 37 == 13 ||
    M % 37 == 14 || M % 37 == 15 || M % 37 == 17 || M % 37 == 18 || M % 37 == 19 ||
    M % 37 == 20 || M % 37 == 22 || M % 37 == 23 || M % 37 == 24 || M % 37 == 29 ||
    M % 37 == 31 || M % 37 == 32 || M % 37 == 35) ||
   (M % 41 == 1 || M % 41 == 2 || M % 41 == 4 || M % 41 == 5 || M % 41 == 8 ||
    M % 41 == 9 || M % 41 == 10 || M % 41 == 16 || M % 41 == 18 || M % 41 == 20 ||
    M % 41 == 21 || M % 41 == 23 || M % 41 == 25 || M % 41 == 31 || M % 41 == 32 ||
    M % 41 == 33 || M % 41 == 36 || M % 41 == 37 || M % 41 == 39 || M % 41 == 40))

private lemma validResQ_eq_of_mod_eq (p m1 m2 : ℕ) (hm : m1 % p = m2 % p) :
    SplitWalk513.validResQ p m1 = SplitWalk513.validResQ p m2 := by
  unfold SplitWalk513.validResQ; dsimp only; rw [hm]

private lemma validResQ_of_split7 (M : ℕ) (h : (M % 7 == 3 || M % 7 == 5 || M % 7 == 6) = true) :
    SplitWalk513.validResQ 7 (2 * M) = true := by
  simp only [SplitWalk513.validResQ, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with (h | h) | h <;> omega

private lemma validResQ_of_split29 (M : ℕ)
    (h : (M % 29 == 2 || M % 29 == 3 || M % 29 == 8 || M % 29 == 10 || M % 29 == 11 ||
          M % 29 == 12 || M % 29 == 14 || M % 29 == 15 || M % 29 == 17 || M % 29 == 18 ||
          M % 29 == 19 || M % 29 == 21 || M % 29 == 26 || M % 29 == 27) = true) :
    SplitWalk513.validResQ 29 (2 * M) = true := by
  have hd : (List.range 29).all (fun r =>
      !(r == 2 || r == 3 || r == 8 || r == 10 || r == 11 || r == 12 || r == 14 ||
        r == 15 || r == 17 || r == 18 || r == 19 || r == 21 || r == 26 || r == 27) ||
      SplitWalk513.validResQ 29 (2 * r)) = true := by decide +kernel
  have hr := List.all_eq_true.mp hd (M % 29) (List.mem_range.mpr (Nat.mod_lt M (by norm_num)))
  simp only [h, Bool.not_true, Bool.false_or] at hr
  have hm : (2 * M) % 29 = (2 * (M % 29)) % 29 := by omega
  rw [validResQ_eq_of_mod_eq _ _ _ hm]; exact hr

private lemma validResQ_of_split37 (M : ℕ)
    (h : (M % 37 == 2 || M % 37 == 5 || M % 37 == 6 || M % 37 == 8 || M % 37 == 13 ||
          M % 37 == 14 || M % 37 == 15 || M % 37 == 17 || M % 37 == 18 || M % 37 == 19 ||
          M % 37 == 20 || M % 37 == 22 || M % 37 == 23 || M % 37 == 24 || M % 37 == 29 ||
          M % 37 == 31 || M % 37 == 32 || M % 37 == 35) = true) :
    SplitWalk513.validResQ 37 (2 * M) = true := by
  have hd : (List.range 37).all (fun r =>
      !(r == 2 || r == 5 || r == 6 || r == 8 || r == 13 || r == 14 || r == 15 || r == 17 || r == 18 ||
        r == 19 || r == 20 || r == 22 || r == 23 || r == 24 || r == 29 || r == 31 || r == 32 || r == 35) ||
      SplitWalk513.validResQ 37 (2 * r)) = true := by decide +kernel
  have hr := List.all_eq_true.mp hd (M % 37) (List.mem_range.mpr (Nat.mod_lt M (by norm_num)))
  simp only [h, Bool.not_true, Bool.false_or] at hr
  have hm : (2 * M) % 37 = (2 * (M % 37)) % 37 := by omega
  rw [validResQ_eq_of_mod_eq _ _ _ hm]; exact hr

private lemma validResQ_of_split41 (M : ℕ)
    (h : (M % 41 == 1 || M % 41 == 2 || M % 41 == 4 || M % 41 == 5 || M % 41 == 8 ||
          M % 41 == 9 || M % 41 == 10 || M % 41 == 16 || M % 41 == 18 || M % 41 == 20 ||
          M % 41 == 21 || M % 41 == 23 || M % 41 == 25 || M % 41 == 31 || M % 41 == 32 ||
          M % 41 == 33 || M % 41 == 36 || M % 41 == 37 || M % 41 == 39 || M % 41 == 40) = true) :
    SplitWalk513.validResQ 41 (2 * M) = true := by
  have hd : (List.range 41).all (fun r =>
      !(r == 1 || r == 2 || r == 4 || r == 5 || r == 8 || r == 9 || r == 10 || r == 16 || r == 18 || r == 20 ||
        r == 21 || r == 23 || r == 25 || r == 31 || r == 32 || r == 33 || r == 36 || r == 37 || r == 39 || r == 40) ||
      SplitWalk513.validResQ 41 (2 * r)) = true := by decide +kernel
  have hr := List.all_eq_true.mp hd (M % 41) (List.mem_range.mpr (Nat.mod_lt M (by norm_num)))
  simp only [h, Bool.not_true, Bool.false_or] at hr
  have hm : (2 * M) % 41 = (2 * (M % 41)) % 41 := by omega
  rw [validResQ_eq_of_mod_eq _ _ _ hm]; exact hr

/-- Headline Conjecture 5 (`r = 0`) at `m = 3`: zero square-divisor hypothesis. -/
theorem conjecture5_m3_split_5_13_killers_7_29_37_41 (n : ℕ)
    (h : isSplit513KillersMod (6 * n + 1) = true) :
    Conjecture5At 3 n := by
  simp only [isSplit513KillersMod, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h5, h13⟩, hk⟩
  have h13' : (6 * n + 1) % 13 = 2 ∨ (6 * n + 1) % 13 = 5 ∨ (6 * n + 1) % 13 = 6 ∨
      (6 * n + 1) % 13 = 7 ∨ (6 * n + 1) % 13 = 8 ∨ (6 * n + 1) % 13 = 11 := by
    rcases h13 with ((((h13 | h13) | h13) | h13) | h13) | h13
    · exact Or.inl h13
    · exact Or.inr (Or.inl h13)
    · exact Or.inr (Or.inr (Or.inl h13))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h13)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h13))))
  have hvq : SplitWalk513.stateValid513 n := ⟨by omega, h5, h13'⟩
  rcases hk with ((h7 | h29) | h37) | h41
  · exact SplitWalk513.killer7_sound n hvq (validResQ_of_split7 _ (by simpa only [Bool.or_eq_true, beq_iff_eq] using h7))
  · exact SplitWalk513.killer29_sound n hvq (validResQ_of_split29 _ (by simpa only [Bool.or_eq_true, beq_iff_eq] using h29))
  · exact SplitWalk513.killer37_sound n hvq (validResQ_of_split37 _ (by simpa only [Bool.or_eq_true, beq_iff_eq] using h37))
  · exact SplitWalk513.killer41_sound n hvq (validResQ_of_split41 _ (by simpa only [Bool.or_eq_true, beq_iff_eq] using h41))

/-- Headline Conjecture 1 (`0 < a n`): covers `37,452 / 219,965 ≈ 17.0263%` of `ℕ`
and `15 / 64 = 23.4375%` of all coprime/prime classes `6n + 1`. -/
theorem conjecture1_split_5_13_killers_7_29_37_41 (n : ℕ)
    (h : isSplit513KillersMod (6 * n + 1) = true) :
    0 < a n :=
  conjecture1_of_conjecture4At_three n
    ((conjecture5At_three_iff_conjecture4At n).mp
      (conjecture5_m3_split_5_13_killers_7_29_37_41 n h))

/-- Direct Conjecture 2 (`m = 3`) corollary (`Conjecture2At 3 n`). -/
theorem conjecture2_m3_split_5_13_killers_7_29_37_41 (n : ℕ)
    (h : isSplit513KillersMod (6 * n + 1) = true) :
    Conjecture2At 3 n :=
  conjecture2At_of_conjecture4At 3 n (by decide)
    ((conjecture5At_three_iff_conjecture4At n).mp
      (conjecture5_m3_split_5_13_killers_7_29_37_41 n h))

/-! ### Exact Rational Density Theorems via 6-Prime CRT Bijection (`Q = 20016815`) -/

private def p5_ok (r : ℕ) : Bool := r == 2 || r == 3
private def p13_ok (r : ℕ) : Bool := r == 2 || r == 5 || r == 6 || r == 7 || r == 8 || r == 11
private def p7_ok (r : ℕ) : Bool := r == 3 || r == 5 || r == 6
private def p29_ok (r : ℕ) : Bool :=
  r == 2 || r == 3 || r == 8 || r == 10 || r == 11 || r == 12 || r == 14 ||
  r == 15 || r == 17 || r == 18 || r == 19 || r == 21 || r == 26 || r == 27
private def p37_ok (r : ℕ) : Bool :=
  r == 2 || r == 5 || r == 6 || r == 8 || r == 13 || r == 14 || r == 15 || r == 17 || r == 18 ||
  r == 19 || r == 20 || r == 22 || r == 23 || r == 24 || r == 29 || r == 31 || r == 32 || r == 35
private def p41_ok (r : ℕ) : Bool :=
  r == 1 || r == 2 || r == 4 || r == 5 || r == 8 || r == 9 || r == 10 || r == 16 || r == 18 || r == 20 ||
  r == 21 || r == 23 || r == 25 || r == 31 || r == 32 || r == 33 || r == 36 || r == 37 || r == 39 || r == 40

private lemma isSplit513KillersMod_eq (M : ℕ) :
    isSplit513KillersMod M =
      (p5_ok (M % 5) && p13_ok (M % 13) &&
       (p7_ok (M % 7) || p29_ok (M % 29) || p37_ok (M % 37) || p41_ok (M % 41))) := rfl

private lemma mod_eq_of_mod_dvd {a b p Q : ℕ} (hd : p ∣ Q) (hab : a % Q = b % Q) :
    a % p = b % p := by
  rw [← Nat.mod_mod_of_dvd a hd, hab, Nat.mod_mod_of_dvd b hd]

private lemma p5_ok_ne_zero (r : ℕ) (h : p5_ok r = true) : (r != 0) = true := by
  simp only [p5_ok, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide

private lemma p13_ok_ne_zero (r : ℕ) (h : p13_ok r = true) : (r != 0) = true := by
  simp only [p13_ok, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

private abbrev CRT6 := Fin 5 × Fin 13 × Fin 7 × Fin 29 × Fin 37 × Fin 41

private def allTrue (_ : ℕ) : Bool := true
private def neZeroB (r : ℕ) : Bool := r != 0

private lemma card_mul_shift_20016815 (P : ℕ → Prop) [DecidablePred P]
    (hmod : ∀ a b, a % 20016815 = b % 20016815 → (P a ↔ P b)) :
    ((Finset.range 20016815).filter fun n => P (6 * n + 1)).card =
    ((Finset.range 20016815).filter P).card := by
  have hinv : Nat.ModEq 20016815 (3336136 * 6) 1 := by norm_num [Nat.ModEq]
  have hinv' : Nat.ModEq 20016815 (6 * 3336136) 1 := by norm_num [Nat.ModEq]
  have hleft : ∀ t : ℕ, Nat.ModEq 20016815 (3336136 * (6 * t + 1)) (t + 3336136) := by
    intro t
    have heq : 3336136 * (6 * t + 1) = (3336136 * 6) * t + 3336136 := by ring
    rw [heq]
    have h1 := (hinv.mul_right t).add_right 3336136
    simpa only [one_mul] using h1
  refine Finset.card_bij (fun n _ => (6 * n + 1) % 20016815) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨Nat.mod_lt _ (by norm_num),
      (hmod (6 * n + 1) ((6 * n + 1) % 20016815) (Nat.mod_mod _ _).symm).mp hn.2⟩
  · intro n1 hn1 n2 hn2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hn1 hn2
    have h1 : Nat.ModEq 20016815 (6 * n1 + 1) (6 * n2 + 1) := heq
    have h2 : Nat.ModEq 20016815 (3336136 * (6 * n1 + 1)) (3336136 * (6 * n2 + 1)) :=
      h1.mul_left 3336136
    have h3 : Nat.ModEq 20016815 (n1 + 3336136) (n2 + 3336136) :=
      (hleft n1).symm.trans (h2.trans (hleft n2))
    have h4 : Nat.ModEq 20016815 n1 n2 := Nat.ModEq.add_right_cancel' 3336136 h3
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hn1.1, Nat.mod_eq_of_lt hn2.1] at h4
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    let n := (3336136 * (m + 20016814)) % 20016815
    have hn_lt : n < 20016815 := Nat.mod_lt _ (by norm_num)
    have h6n : Nat.ModEq 20016815 (6 * n + 1) m := by
      have h1 : Nat.ModEq 20016815 n (3336136 * (m + 20016814)) := Nat.mod_modEq _ _
      have h2 : Nat.ModEq 20016815 (6 * n + 1) (6 * (3336136 * (m + 20016814)) + 1) :=
        (h1.mul_left 6).add_right 1
      have heq1 : 6 * (3336136 * (m + 20016814)) + 1 = (6 * 3336136) * (m + 20016814) + 1 := by ring
      have h3 : Nat.ModEq 20016815 ((6 * 3336136) * (m + 20016814) + 1) (m + 20016815) := by
        have ht := (hinv'.mul_right (m + 20016814)).add_right 1
        have heq2 : 1 * (m + 20016814) + 1 = m + 20016815 := by ring
        rwa [heq2] at ht
      have h4 : Nat.ModEq 20016815 (m + 20016815) m := by
        simp [Nat.ModEq]
      rw [heq1] at h2
      exact h2.trans (h3.trans h4)
    have h6n_eq : (6 * n + 1) % 20016815 = m := by
      change (6 * n + 1) % 20016815 = m % 20016815 at h6n
      rwa [Nat.mod_eq_of_lt hm.1] at h6n
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt,
      (hmod _ m (by rw [h6n_eq, Nat.mod_eq_of_lt hm.1])).mpr hm.2⟩, h6n_eq⟩

private lemma card_crt6_eq {P : ℕ → Prop} [DecidablePred P]
    {Q : CRT6 → Prop} [DecidablePred Q]
    (heq : ∀ m : ℕ, P m ↔ Q (⟨m % 5, Nat.mod_lt m (by decide)⟩,
                             ⟨m % 13, Nat.mod_lt m (by decide)⟩,
                             ⟨m % 7, Nat.mod_lt m (by decide)⟩,
                             ⟨m % 29, Nat.mod_lt m (by decide)⟩,
                             ⟨m % 37, Nat.mod_lt m (by decide)⟩,
                             ⟨m % 41, Nat.mod_lt m (by decide)⟩)) :
    ((Finset.range 20016815).filter P).card = (Finset.univ.filter Q).card := by
  let f : ℕ → CRT6 := fun m =>
    (⟨m % 5, Nat.mod_lt m (by decide)⟩,
     ⟨m % 13, Nat.mod_lt m (by decide)⟩,
     ⟨m % 7, Nat.mod_lt m (by decide)⟩,
     ⟨m % 29, Nat.mod_lt m (by decide)⟩,
     ⟨m % 37, Nat.mod_lt m (by decide)⟩,
     ⟨m % 41, Nat.mod_lt m (by decide)⟩)
  have hinj : ∀ a ∈ Finset.range 20016815, ∀ b ∈ Finset.range 20016815, f a = f b → a = b := by
    intro a ha b hb hfab
    simp only [Finset.mem_range] at ha hb
    have h5 : a % 5 = b % 5 := congrArg (fun x => x.1.val) hfab
    have h13 : a % 13 = b % 13 := congrArg (fun x => x.2.1.val) hfab
    have h7 : a % 7 = b % 7 := congrArg (fun x => x.2.2.1.val) hfab
    have h29 : a % 29 = b % 29 := congrArg (fun x => x.2.2.2.1.val) hfab
    have h37 : a % 37 = b % 37 := congrArg (fun x => x.2.2.2.2.1.val) hfab
    have h41 : a % 41 = b % 41 := congrArg (fun x => x.2.2.2.2.2.val) hfab
    have hd : ∀ (p : ℕ), a % p = b % p → p ∣ ((a : ℤ) - (b : ℤ)).natAbs := fun p hp =>
      Int.natCast_dvd.mp (Int.natCast_modEq_iff.mpr hp.symm).dvd
    have d65 := (by norm_num : Nat.Coprime 5 13).mul_dvd_of_dvd_of_dvd (hd 5 h5) (hd 13 h13)
    have d455 := (by norm_num : Nat.Coprime 65 7).mul_dvd_of_dvd_of_dvd d65 (hd 7 h7)
    have d13195 := (by norm_num : Nat.Coprime 455 29).mul_dvd_of_dvd_of_dvd d455 (hd 29 h29)
    have d488215 := (by norm_num : Nat.Coprime 13195 37).mul_dvd_of_dvd_of_dvd d13195 (hd 37 h37)
    have dQ : 20016815 ∣ ((a : ℤ) - (b : ℤ)).natAbs :=
      (by norm_num : Nat.Coprime 488215 41).mul_dvd_of_dvd_of_dvd d488215 (hd 41 h41)
    have hlt : ((a : ℤ) - (b : ℤ)).natAbs < 20016815 := by
      zify; rw [abs_lt]; constructor <;> linarith
    have h0 : ((a : ℤ) - (b : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt dQ hlt
    have hsub : (a : ℤ) - (b : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
    exact Int.ofNat.inj (sub_eq_zero.mp hsub)
  have hcard_all : ((Finset.range 20016815).image f).card = (Finset.univ : Finset CRT6).card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), Finset.card_range]
    change 20016815 = Fintype.card CRT6
    simp only [CRT6, Fintype.card_prod, Fintype.card_fin]
  have himg_eq : (Finset.range 20016815).image f = (Finset.univ : Finset CRT6) :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard_all])
  refine Finset.card_bij (fun m _ => f m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ _, (heq m).mp hm.2⟩
  · intro a ha b hb hfab
    simp only [Finset.mem_filter] at ha hb
    exact hinj a ha.1 b hb.1 hfab
  · intro t ht
    simp only [Finset.mem_filter] at ht
    have htm : t ∈ (Finset.range 20016815).image f := by rw [himg_eq]; exact Finset.mem_univ t
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp htm
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, (heq m).mpr ht.2⟩, rfl⟩

private lemma card_fin_filter (m : ℕ) (f : ℕ → Bool) :
    (Finset.univ.filter fun x : Fin m => f x.val = true).card =
    ((List.range m).countP f) := by
  have h1 : (Finset.univ.filter fun x : Fin m => f x.val = true).card =
      ((Finset.range m).filter fun x => f x = true).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨x.isLt, hx.2⟩
    · intro x _ y _ h; exact Fin.ext h
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx
      exact ⟨⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
  rw [h1, ← List.toFinset_range, ← List.toFinset_filter]
  have hnd : ((List.range m).filter f).Nodup := List.Nodup.filter f List.nodup_range
  rw [List.toFinset_card_of_nodup hnd, List.countP_eq_length_filter]

private lemma card_crt6_prod (f5 f13 f7 f29 f37 f41 : ℕ → Bool) :
    (Finset.univ.filter fun t : CRT6 =>
      f5 t.1.val = true ∧ f13 t.2.1.val = true ∧ f7 t.2.2.1.val = true ∧
      f29 t.2.2.2.1.val = true ∧ f37 t.2.2.2.2.1.val = true ∧ f41 t.2.2.2.2.2.val = true).card =
    (Finset.univ.filter (fun x : Fin 5 => f5 x.val = true)).card *
    ((Finset.univ.filter (fun x : Fin 13 => f13 x.val = true)).card *
     ((Finset.univ.filter (fun x : Fin 7 => f7 x.val = true)).card *
      ((Finset.univ.filter (fun x : Fin 29 => f29 x.val = true)).card *
       ((Finset.univ.filter (fun x : Fin 37 => f37 x.val = true)).card *
        (Finset.univ.filter (fun x : Fin 41 => f41 x.val = true)).card)))) := by
  have h : (Finset.univ.filter fun t : CRT6 =>
      f5 t.1.val = true ∧ f13 t.2.1.val = true ∧ f7 t.2.2.1.val = true ∧
      f29 t.2.2.2.1.val = true ∧ f37 t.2.2.2.2.1.val = true ∧ f41 t.2.2.2.2.2.val = true) =
    (Finset.univ.filter (fun x : Fin 5 => f5 x.val = true)) ×ˢ
    ((Finset.univ.filter (fun x : Fin 13 => f13 x.val = true)) ×ˢ
     ((Finset.univ.filter (fun x : Fin 7 => f7 x.val = true)) ×ˢ
      ((Finset.univ.filter (fun x : Fin 29 => f29 x.val = true)) ×ˢ
       ((Finset.univ.filter (fun x : Fin 37 => f37 x.val = true)) ×ˢ
        (Finset.univ.filter (fun x : Fin 41 => f41 x.val = true)))))) := by
    ext ⟨a, b, c, d, e, g⟩; simp
  rw [h, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product]

private lemma card_crt6_base_or (f5 f13 f7 f29 f37 f41 g7 g29 g37 g41 : ℕ → Bool) :
    (Finset.univ.filter fun t : CRT6 =>
      f5 t.1.val = true ∧ f13 t.2.1.val = true ∧ g7 t.2.2.1.val = true ∧ g29 t.2.2.2.1.val = true ∧
      g37 t.2.2.2.2.1.val = true ∧ g41 t.2.2.2.2.2.val = true ∧
      (f7 t.2.2.1.val = true ∨ f29 t.2.2.2.1.val = true ∨ f37 t.2.2.2.2.1.val = true ∨ f41 t.2.2.2.2.2.val = true)).card =
    (Finset.univ.filter fun t : CRT6 =>
      f5 t.1.val = true ∧ f13 t.2.1.val = true ∧ g7 t.2.2.1.val = true ∧ g29 t.2.2.2.1.val = true ∧
      g37 t.2.2.2.2.1.val = true ∧ g41 t.2.2.2.2.2.val = true).card -
    (Finset.univ.filter fun t : CRT6 =>
      f5 t.1.val = true ∧ f13 t.2.1.val = true ∧
      (g7 t.2.2.1.val && !f7 t.2.2.1.val) = true ∧ (g29 t.2.2.2.1.val && !f29 t.2.2.2.1.val) = true ∧
      (g37 t.2.2.2.2.1.val && !f37 t.2.2.2.2.1.val) = true ∧ (g41 t.2.2.2.2.2.val && !f41 t.2.2.2.2.2.val) = true).card := by
  let S := Finset.univ.filter fun t : CRT6 =>
    f5 t.1.val = true ∧ f13 t.2.1.val = true ∧ g7 t.2.2.1.val = true ∧ g29 t.2.2.2.1.val = true ∧
    g37 t.2.2.2.2.1.val = true ∧ g41 t.2.2.2.2.2.val = true
  let A := Finset.univ.filter fun t : CRT6 =>
    f5 t.1.val = true ∧ f13 t.2.1.val = true ∧ g7 t.2.2.1.val = true ∧ g29 t.2.2.2.1.val = true ∧
    g37 t.2.2.2.2.1.val = true ∧ g41 t.2.2.2.2.2.val = true ∧
    (f7 t.2.2.1.val = true ∨ f29 t.2.2.2.1.val = true ∨ f37 t.2.2.2.2.1.val = true ∨ f41 t.2.2.2.2.2.val = true)
  let B := Finset.univ.filter fun t : CRT6 =>
    f5 t.1.val = true ∧ f13 t.2.1.val = true ∧
    (g7 t.2.2.1.val && !f7 t.2.2.1.val) = true ∧ (g29 t.2.2.2.1.val && !f29 t.2.2.2.1.val) = true ∧
    (g37 t.2.2.2.2.1.val && !f37 t.2.2.2.2.1.val) = true ∧ (g41 t.2.2.2.2.2.val && !f41 t.2.2.2.2.2.val) = true
  have hunion : A ∪ B = S := by
    ext t; simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro (⟨a, b, c, d, e, g, _⟩ | ⟨a, b, ⟨c, _⟩, ⟨d, _⟩, ⟨e, _⟩, ⟨g, _⟩⟩) <;> exact ⟨a, b, c, d, e, g⟩
    · rintro ⟨a, b, c, d, e, g⟩
      by_cases hor : f7 t.2.2.1.val = true ∨ f29 t.2.2.2.1.val = true ∨ f37 t.2.2.2.2.1.val = true ∨ f41 t.2.2.2.2.2.val = true
      · exact Or.inl ⟨a, b, c, d, e, g, hor⟩
      · have ⟨h7n, h29n, h37n, h41n⟩ :
            f7 t.2.2.1.val ≠ true ∧ f29 t.2.2.2.1.val ≠ true ∧
            f37 t.2.2.2.2.1.val ≠ true ∧ f41 t.2.2.2.2.2.val ≠ true := by tauto
        exact Or.inr ⟨a, b,
          ⟨c, by cases h : f7 t.2.2.1.val <;> simp_all⟩,
          ⟨d, by cases h : f29 t.2.2.2.1.val <;> simp_all⟩,
          ⟨e, by cases h : f37 t.2.2.2.2.1.val <;> simp_all⟩,
          ⟨g, by cases h : f41 t.2.2.2.2.2.val <;> simp_all⟩⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true'] at htA htB
    rcases htA.2.2.2.2.2.2 with h | h | h | h
    · rw [h] at htB; cases htB.2.2.1.2
    · rw [h] at htB; cases htB.2.2.2.1.2
    · rw [h] at htB; cases htB.2.2.2.2.1.2
    · rw [h] at htB; cases htB.2.2.2.2.2.2
  have hadd : A.card + B.card = S.card :=
    (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  change A.card = S.card - B.card
  omega

private lemma coprime_20016815_iff (m : ℕ) :
    Nat.Coprime m 20016815 ↔
    (m % 5 != 0) = true ∧ (m % 13 != 0) = true ∧ (m % 7 != 0) = true ∧
    (m % 29 != 0) = true ∧ (m % 37 != 0) = true ∧ (m % 41 != 0) = true := by
  have hdvd : ∀ p : ℕ, Nat.Prime p → (Nat.Coprime m p ↔ (m % p != 0) = true) := fun p hp => by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    simp [bne_iff_ne]
  have heq : (20016815 : ℕ) = 5 * (13 * (7 * (29 * (37 * 41)))) := by norm_num
  rw [heq, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      hdvd 5 (by decide), hdvd 13 (by decide), hdvd 7 (by decide),
      hdvd 29 (by decide), hdvd 37 (by decide), hdvd 41 (by decide)]

/-- Exact natural-number asymptotic density over the full CRT period
`Q = 5 * 13 * 7 * 29 * 37 * 41 = 20016815`:
`3,408,132 / 20,016,815 = 37,452 / 219,965 > 17 / 100` (`≈ 17.0263%`). -/
theorem conjecture1_split_5_13_nat_density :
    ((((Finset.range 20016815).filter fun n => isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
      (20016815 : ℚ) = 37452 / 219965) ∧
    (17 : ℚ) / 100 <
      (((Finset.range 20016815).filter fun n => isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
        (20016815 : ℚ) := by
  have hmod : ∀ a b, a % 20016815 = b % 20016815 →
      (isSplit513KillersMod a = true ↔ isSplit513KillersMod b = true) := by
    intro a b hab
    rw [isSplit513KillersMod_eq, isSplit513KillersMod_eq,
      mod_eq_of_mod_dvd (by norm_num : 5 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 13 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 7 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 29 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 37 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 41 ∣ 20016815) hab]
  have hcard : ((Finset.range 20016815).filter fun n => isSplit513KillersMod (6 * n + 1) = true).card = 3408132 := by
    rw [card_mul_shift_20016815 (fun m => isSplit513KillersMod m = true) hmod]
    rw [card_crt6_eq (Q := fun t : CRT6 =>
      p5_ok t.1.val = true ∧ p13_ok t.2.1.val = true ∧
      allTrue t.2.2.1.val = true ∧ allTrue t.2.2.2.1.val = true ∧
      allTrue t.2.2.2.2.1.val = true ∧ allTrue t.2.2.2.2.2.val = true ∧
      (p7_ok t.2.2.1.val = true ∨ p29_ok t.2.2.2.1.val = true ∨
       p37_ok t.2.2.2.2.1.val = true ∨ p41_ok t.2.2.2.2.2.val = true))]
    · rw [card_crt6_base_or p5_ok p13_ok p7_ok p29_ok p37_ok p41_ok
        allTrue allTrue allTrue allTrue]
      rw [card_crt6_prod p5_ok p13_ok allTrue allTrue allTrue allTrue,
          card_crt6_prod p5_ok p13_ok
            (fun r => allTrue r && !p7_ok r)
            (fun r => allTrue r && !p29_ok r)
            (fun r => allTrue r && !p37_ok r)
            (fun r => allTrue r && !p41_ok r)]
      simp only [card_fin_filter]
      rw [card_fin_filter 7 (fun r => allTrue r && !p7_ok r),
          card_fin_filter 29 (fun r => allTrue r && !p29_ok r),
          card_fin_filter 37 (fun r => allTrue r && !p37_ok r),
          card_fin_filter 41 (fun r => allTrue r && !p41_ok r)]
      have c5 : (List.range 5).countP p5_ok = 2 := by decide +kernel
      have c13 : (List.range 13).countP p13_ok = 6 := by decide +kernel
      have c7t : (List.range 7).countP allTrue = 7 := by decide +kernel
      have c29t : (List.range 29).countP allTrue = 29 := by decide +kernel
      have c37t : (List.range 37).countP allTrue = 37 := by decide +kernel
      have c41t : (List.range 41).countP allTrue = 41 := by decide +kernel
      have c7n : (List.range 7).countP (fun r => allTrue r && !p7_ok r) = 4 := by decide +kernel
      have c29n : (List.range 29).countP (fun r => allTrue r && !p29_ok r) = 15 := by decide +kernel
      have c37n : (List.range 37).countP (fun r => allTrue r && !p37_ok r) = 19 := by decide +kernel
      have c41n : (List.range 41).countP (fun r => allTrue r && !p41_ok r) = 21 := by decide +kernel
      rw [c5, c13, c7t, c29t, c37t, c41t, c7n, c29n, c37n, c41n]
    · intro m
      rw [isSplit513KillersMod_eq]
      simp only [allTrue, Bool.and_eq_true, Bool.or_eq_true, true_and]
      tauto
  rw [hcard]
  norm_num

/-- Exact coprime / prime-class density among reduced classes `M = 6n + 1` coprime to `Q = 20016815`
(`φ(Q) = 11,612,160`, qualifying count `2,721,600`, exact ratio `15 / 64 = 23.4375%`). -/
theorem conjecture1_split_5_13_prime_density :
    ((((Finset.range 20016815).filter fun n =>
        Nat.Coprime (6 * n + 1) 20016815 ∧ isSplit513KillersMod (6 * n + 1) = true).card : ℚ) /
      (((Finset.range 20016815).filter fun n =>
        Nat.Coprime (6 * n + 1) 20016815).card : ℚ) = 15 / 64) := by
  have hmod_cop : ∀ a b, a % 20016815 = b % 20016815 →
      (Nat.Coprime a 20016815 ↔ Nat.Coprime b 20016815) := by
    intro a b hab
    rw [coprime_20016815_iff, coprime_20016815_iff,
      mod_eq_of_mod_dvd (by norm_num : 5 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 13 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 7 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 29 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 37 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 41 ∣ 20016815) hab]
  have hmod_both : ∀ a b, a % 20016815 = b % 20016815 →
      ((Nat.Coprime a 20016815 ∧ isSplit513KillersMod a = true) ↔
       (Nat.Coprime b 20016815 ∧ isSplit513KillersMod b = true)) := by
    intro a b hab
    rw [hmod_cop a b hab, isSplit513KillersMod_eq, isSplit513KillersMod_eq,
      mod_eq_of_mod_dvd (by norm_num : 5 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 13 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 7 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 29 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 37 ∣ 20016815) hab,
      mod_eq_of_mod_dvd (by norm_num : 41 ∣ 20016815) hab]
  have hden : ((Finset.range 20016815).filter fun n => Nat.Coprime (6 * n + 1) 20016815).card = 11612160 := by
    rw [card_mul_shift_20016815 (fun m => Nat.Coprime m 20016815) hmod_cop]
    rw [card_crt6_eq (Q := fun t : CRT6 =>
      neZeroB t.1.val = true ∧ neZeroB t.2.1.val = true ∧
      neZeroB t.2.2.1.val = true ∧ neZeroB t.2.2.2.1.val = true ∧
      neZeroB t.2.2.2.2.1.val = true ∧ neZeroB t.2.2.2.2.2.val = true)]
    · rw [card_crt6_prod neZeroB neZeroB neZeroB neZeroB neZeroB neZeroB]
      simp only [card_fin_filter]
      have c5 : (List.range 5).countP neZeroB = 4 := by decide +kernel
      have c13 : (List.range 13).countP neZeroB = 12 := by decide +kernel
      have c7 : (List.range 7).countP neZeroB = 6 := by decide +kernel
      have c29 : (List.range 29).countP neZeroB = 28 := by decide +kernel
      have c37 : (List.range 37).countP neZeroB = 36 := by decide +kernel
      have c41 : (List.range 41).countP neZeroB = 40 := by decide +kernel
      rw [c5, c13, c7, c29, c37, c41]
    · exact coprime_20016815_iff
  have hnum : ((Finset.range 20016815).filter fun n =>
      Nat.Coprime (6 * n + 1) 20016815 ∧ isSplit513KillersMod (6 * n + 1) = true).card = 2721600 := by
    rw [card_mul_shift_20016815 (fun m => Nat.Coprime m 20016815 ∧ isSplit513KillersMod m = true) hmod_both]
    rw [card_crt6_eq (Q := fun t : CRT6 =>
      p5_ok t.1.val = true ∧ p13_ok t.2.1.val = true ∧
      neZeroB t.2.2.1.val = true ∧ neZeroB t.2.2.2.1.val = true ∧
      neZeroB t.2.2.2.2.1.val = true ∧ neZeroB t.2.2.2.2.2.val = true ∧
      (p7_ok t.2.2.1.val = true ∨ p29_ok t.2.2.2.1.val = true ∨
       p37_ok t.2.2.2.2.1.val = true ∨ p41_ok t.2.2.2.2.2.val = true))]
    · rw [card_crt6_base_or p5_ok p13_ok p7_ok p29_ok p37_ok p41_ok
        neZeroB neZeroB neZeroB neZeroB]
      rw [card_crt6_prod p5_ok p13_ok neZeroB neZeroB neZeroB neZeroB,
          card_crt6_prod p5_ok p13_ok
            (fun r => neZeroB r && !p7_ok r)
            (fun r => neZeroB r && !p29_ok r)
            (fun r => neZeroB r && !p37_ok r)
            (fun r => neZeroB r && !p41_ok r)]
      simp only [card_fin_filter]
      rw [card_fin_filter 7 (fun r => neZeroB r && !p7_ok r),
          card_fin_filter 29 (fun r => neZeroB r && !p29_ok r),
          card_fin_filter 37 (fun r => neZeroB r && !p37_ok r),
          card_fin_filter 41 (fun r => neZeroB r && !p41_ok r)]
      have c5 : (List.range 5).countP p5_ok = 2 := by decide +kernel
      have c13 : (List.range 13).countP p13_ok = 6 := by decide +kernel
      have c7 : (List.range 7).countP neZeroB = 6 := by decide +kernel
      have c29 : (List.range 29).countP neZeroB = 28 := by decide +kernel
      have c37 : (List.range 37).countP neZeroB = 36 := by decide +kernel
      have c41 : (List.range 41).countP neZeroB = 40 := by decide +kernel
      have c7n : (List.range 7).countP (fun r => neZeroB r && !p7_ok r) = 3 := by decide +kernel
      have c29n : (List.range 29).countP (fun r => neZeroB r && !p29_ok r) = 14 := by decide +kernel
      have c37n : (List.range 37).countP (fun r => neZeroB r && !p37_ok r) = 18 := by decide +kernel
      have c41n : (List.range 41).countP (fun r => neZeroB r && !p41_ok r) = 20 := by decide +kernel
      rw [c5, c13, c7, c29, c37, c41, c7n, c29n, c37n, c41n]
    · intro m
      rw [coprime_20016815_iff, isSplit513KillersMod_eq]
      simp only [neZeroB, Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · rintro ⟨⟨_, _, c7, c29, c37, c41⟩, ⟨h5, h13⟩, hor⟩
        exact ⟨h5, h13, c7, c29, c37, c41, by simpa only [or_assoc] using hor⟩
      · rintro ⟨h5, h13, c7, c29, c37, c41, hor⟩
        exact ⟨⟨p5_ok_ne_zero _ h5, p13_ok_ne_zero _ h13, c7, c29, c37, c41⟩, ⟨h5, h13⟩,
          by simpa only [or_assoc] using hor⟩
  rw [hnum, hden]
  norm_num

end OeisA160324
