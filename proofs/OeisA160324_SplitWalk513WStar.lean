module

public import OeisA160324_SplitWalk513W4_S1
public import OeisA160324_SplitWalk513W4_S2
public import OeisA160324_SplitWalk513W4_S3
public import OeisA160324_SplitWalk513W4_S4
public import OeisA160324_SplitWalk513W4_S5
public import OeisA160324_SplitWalk513W4_S6
public import OeisA160324_SplitWalk513W4_S7
public import OeisA160324_SplitWalk513W4_S8
public import OeisA160324_SplitWalk513W4_S9
public import OeisA160324_SplitWalk513W4_S10
public import OeisA160324_SplitWalk513W4_S11
public import OeisA160324_SplitWalk513W4_S12
public import OeisA160324_SplitWalk513W4_S13

/-! # Phase 11 (`v10.0`) — `{5, 13}` `W₄` → `W*` Avalanche (`1,270 → 1,351`, `B₁₄ = 14`) -/

@[expose] public section

namespace OeisA160324.SplitWalk513

open OeisA160324.SplitWalk5713

def w4AllKeys513 : List (ℕ × ℕ) :=
  shard1Keys513 ++ shard2Keys513 ++ shard3Keys513 ++ shard4Keys513 ++ shard5Keys513 ++ shard6Keys513 ++ shard7Keys513 ++ shard8Keys513 ++ shard9Keys513 ++ shard10Keys513 ++ shard11Keys513 ++ shard12Keys513 ++ shard13Keys513

def w4Row513 (s5 : ℕ) : ℕ :=
  match s5 with
  | 0 => 2471044338398813885680320479
  | 1 => 2166357289673435136808443887
  | 2 => 2475880078489695722145840127
  | 3 => 2475880078570760547650764799
  | 4 => 2069449456333912248168742911
  | 5 => 2164883911438833213180440439
  | 6 => 2475728962825292123618672607
  | 7 => 2165750465724501575478542335
  | 8 => 2083846885134664609067564799
  | 9 => 1856907695366928374274457599
  | 10 => 2475803340115413917929308159
  | 11 => 2475275615660950994781470719
  | 12 => 2475879930708559991784079359
  | 13 => 2166395031855927333653704575
  | 14 => 2398489862715014275552772093
  | _ => 0
def inW4_513 (s5 s13 : ℕ) : Bool := (w4Row513 s5).testBit s13

private lemma w4_513_mask_ok :
    ((List.range 15).all fun s5 => (List.range 91).all fun s13 => !inW4_513 s5 s13 || w4AllKeys513.contains (s5, s13)) = true := by
  decide +kernel

lemma w4_513_sound {s5 s13 : ℕ} (hs5 : s5 < 15) (hs13 : s13 < 91) (hin : inW4_513 s5 s13 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (_hvq : stateValid513 n)
    (hweyl : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (hv5 : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (hv13 : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp w4_513_mask_ok s5 (List.mem_range.mpr hs5)) s13 (List.mem_range.mpr hs13)
  simp only [hin, Bool.not_true, Bool.false_or, List.contains_iff_mem, w4AllKeys513, List.mem_append] at hc
  rcases hc with ((((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13)
  · exact shard1_sound513 s5 s13 h1 n v hweyl hsph hv5 hv13
  · exact shard2_sound513 s5 s13 h2 n v hweyl hsph hv5 hv13
  · exact shard3_sound513 s5 s13 h3 n v hweyl hsph hv5 hv13
  · exact shard4_sound513 s5 s13 h4 n v hweyl hsph hv5 hv13
  · exact shard5_sound513 s5 s13 h5 n v hweyl hsph hv5 hv13
  · exact shard6_sound513 s5 s13 h6 n v hweyl hsph hv5 hv13
  · exact shard7_sound513 s5 s13 h7 n v hweyl hsph hv5 hv13
  · exact shard8_sound513 s5 s13 h8 n v hweyl hsph hv5 hv13
  · exact shard9_sound513 s5 s13 h9 n v hweyl hsph hv5 hv13
  · exact shard10_sound513 s5 s13 h10 n v hweyl hsph hv5 hv13
  · exact shard11_sound513 s5 s13 h11 n v hweyl hsph hv5 hv13
  · exact shard12_sound513 s5 s13 h12 n v hweyl hsph hv5 hv13
  · exact shard13_sound513 s5 s13 h13 n v hweyl hsph hv5 hv13

def inWAt513_0 : ℕ → ℕ → Bool := inW4_513
private lemma wAt513_0_sound {s5 s13 : ℕ} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWAt513_0 s5 s13 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)
    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n :=
  w4_513_sound h5 h13 hin n v hvq hw hs h5e h13e

def wRow513_1 (s5 : ℕ) : ℕ :=
  match s5 with
  | 0 => 2471044375292302033099423711
  | 1 => 2475842299638895393609089023
  | 2 => 2475880078570760549798247423
  | 3 => 2475880078570760547650764799
  | 4 => 2456461705143242369242497023
  | 5 => 2474671152751110736217862015
  | 6 => 2475728962825294322641928191
  | 7 => 2475235475545848843226578943
  | 8 => 2398168815719577076505640703
  | 9 => 1856910056550169809097064447
  | 10 => 2475803340115413917929308159
  | 11 => 2475880078570758309905694719
  | 12 => 2475879930708577583970123775
  | 13 => 2166395068749415481072812031
  | 14 => 2398489936648357558280519677
  | _ => 0
def inWAt513_1 (s5 s13 : ℕ) : Bool := (wRow513_1 s5).testBit s13
private def hop513_1_entries : List HopEntry513 := [
  .r3 0 65 [3,0,2,0,2,0],
  .r3 1 4 [1,0,2,0,1,0],
  .r3 1 13 [1,0,2,0,1,0],
  .r3 1 57 [3,0,2,0,2,0],
  .r3 1 88 [1,0,2,0,1,0],
  .r3 2 35 [3,0,2,0,2,0],
  .a5 2 53 3,
  .r3 2 56 [1,2,2,1,1,3],
  .r3 4 46 [1,0,2,0,1,0],
  .a5 4 58 2,
  .r3 4 59 [3,0,2,0,2,0],
  .r3 4 67 [1,0,2,0,1,0],
  .r3 4 72 [1,0,3,0,1,0],
  .r3 4 77 [3,0,2,0,2,0],
  .b13 4 86 6,
  .r3 4 88 [3,0,2,0,2,0],
  .a5 5 3 3,
  .a5 5 55 3,
  .a5 5 78 4,
  .r3 5 88 [1,0,2,0,1,0],
  .r3 6 5 [1,2,2,1,1,3],
  .r3 6 41 [1,0,2,0,1,0],
  .r3 7 41 [1,0,2,0,1,0],
  .a5 7 88 5,
  .r3 8 22 [1,0,2,0,1,0],
  .a5 8 34 5,
  .a5 8 65 2,
  .r3 8 70 [1,0,2,0,1,0],
  .r3 8 82 [1,2,2,1,1,3],
  .a5 8 88 5,
  .r3 9 71 [1,0,3,0,1,0],
  .b13 11 29 13,
  .b13 11 79 13,
  .r3 12 44 [1,0,2,0,1,0],
  .a5 13 7 2,
  .r3 13 12 [1,0,2,0,1,0],
  .a5 13 65 2,
  .a5 14 51 5,
  .r3 14 57 [1,0,2,0,1,0],
  .r3 14 66 [1,2,2,1,1,3]
]
private def hop513_1_c0 : List HopEntry513 := [.r3 0 65 [3,0,2,0,2,0], .r3 1 4 [1,0,2,0,1,0], .r3 1 13 [1,0,2,0,1,0], .r3 1 57 [3,0,2,0,2,0], .r3 1 88 [1,0,2,0,1,0], .r3 2 35 [3,0,2,0,2,0], .a5 2 53 3, .r3 2 56 [1,2,2,1,1,3], .r3 4 46 [1,0,2,0,1,0], .a5 4 58 2]
private lemma hop513_1_c0_ok : hop513_1_c0.all (checkHopEntry513 inWAt513_0) = true := by decide +kernel
private def hop513_1_c1 : List HopEntry513 := [.r3 4 59 [3,0,2,0,2,0], .r3 4 67 [1,0,2,0,1,0], .r3 4 72 [1,0,3,0,1,0], .r3 4 77 [3,0,2,0,2,0], .b13 4 86 6, .r3 4 88 [3,0,2,0,2,0], .a5 5 3 3, .a5 5 55 3, .a5 5 78 4, .r3 5 88 [1,0,2,0,1,0]]
private lemma hop513_1_c1_ok : hop513_1_c1.all (checkHopEntry513 inWAt513_0) = true := by decide +kernel
private def hop513_1_c2 : List HopEntry513 := [.r3 6 5 [1,2,2,1,1,3], .r3 6 41 [1,0,2,0,1,0], .r3 7 41 [1,0,2,0,1,0], .a5 7 88 5, .r3 8 22 [1,0,2,0,1,0], .a5 8 34 5, .a5 8 65 2, .r3 8 70 [1,0,2,0,1,0], .r3 8 82 [1,2,2,1,1,3], .a5 8 88 5]
private lemma hop513_1_c2_ok : hop513_1_c2.all (checkHopEntry513 inWAt513_0) = true := by decide +kernel
private def hop513_1_c3 : List HopEntry513 := [.r3 9 71 [1,0,3,0,1,0], .b13 11 29 13, .b13 11 79 13, .r3 12 44 [1,0,2,0,1,0], .a5 13 7 2, .r3 13 12 [1,0,2,0,1,0], .a5 13 65 2, .a5 14 51 5, .r3 14 57 [1,0,2,0,1,0], .r3 14 66 [1,2,2,1,1,3]]
private lemma hop513_1_c3_ok : hop513_1_c3.all (checkHopEntry513 inWAt513_0) = true := by decide +kernel
private lemma hop513_1_split : hop513_1_entries = hop513_1_c0 ++ hop513_1_c1 ++ hop513_1_c2 ++ hop513_1_c3 := by rfl
private lemma hop513_1_all_ok : hop513_1_entries.all (checkHopEntry513 inWAt513_0) = true := by
  rw [hop513_1_split]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨hop513_1_c0_ok, hop513_1_c1_ok⟩, hop513_1_c2_ok⟩, hop513_1_c3_ok⟩
private lemma hop513_1_cover :
    ((List.range 15).all fun s5 => (List.range 91).all fun s13 =>
      !inWAt513_1 s5 s13 || (inWAt513_0 s5 s13 || hop513_1_entries.any (fun e => e.key == (s5, s13)))) = true := by decide +kernel
private lemma wAt513_1_sound {s5 s13 : ℕ} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWAt513_1 s5 s13 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)
    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop513_1_cover s5 (List.mem_range.mpr h5)) s13 (List.mem_range.mpr h13)
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with hprev | ⟨e, he_mem, hkey⟩
  · exact wAt513_0_sound h5 h13 hprev n v hvq hw hs h5e h13e
  · exact hopEntry513_sound (fun a b ha hb h' w hww hws h5' h13' => wAt513_0_sound ha hb h' n w hvq hww hws h5' h13')
      (List.all_eq_true.mp hop513_1_all_ok e he_mem) hvq v hw hs (by rw [hkey]; exact h5e) (by rw [hkey]; exact h13e)

def wRow513_2 (s5 : ℕ) : ℕ :=
  match s5 with
  | 0 => 2471044375292302033099423711
  | 1 => 2475842299638897592636538879
  | 2 => 2475880078570760549798247423
  | 3 => 2475880078570760549798248447
  | 4 => 2456461705143242369242497023
  | 5 => 2474671152751145920589987711
  | 6 => 2475880078552746151288766463
  | 7 => 2475235475545848843226578943
  | 8 => 2475577847115785699126673407
  | 9 => 2475880078498702955760320511
  | 10 => 2475878897979139832386945023
  | 11 => 2475880078570760513291026431
  | 12 => 2475880078282530173646536703
  | 13 => 2475880078570760549798117375
  | 14 => 2475861189103702621554737149
  | _ => 0
def inWAt513_2 (s5 s13 : ℕ) : Bool := (wRow513_2 s5).testBit s13
private def hop513_2_entries : List HopEntry513 := [
  .a5 1 22 2,
  .a5 1 41 0,
  .r3 3 31 [1,2,2,1,1,3],
  .a5 5 12 3,
  .r3 5 15 [1,0,3,0,1,0],
  .a5 5 45 3,
  .a5 6 77 0,
  .a5 8 8 5,
  .a5 8 17 5,
  .a5 8 41 2,
  .r3 8 53 [1,0,2,0,1,0],
  .b13 8 75 13,
  .a5 8 86 5,
  .b13 9 61 7,
  .a5 9 89 3,
  .r3 10 27 [1,0,2,0,1,0],
  .b13 10 76 3,
  .a5 11 26 2,
  .a5 11 32 1,
  .a5 11 41 2,
  .a5 12 67 3,
  .r3 13 19 [1,0,2,0,1,0],
  .a5 13 88 2,
  .a5 14 43 5,
  .a5 14 86 5
]
private def hop513_2_c0 : List HopEntry513 := [.a5 1 22 2, .a5 1 41 0, .r3 3 31 [1,2,2,1,1,3], .a5 5 12 3, .r3 5 15 [1,0,3,0,1,0], .a5 5 45 3, .a5 6 77 0, .a5 8 8 5, .a5 8 17 5, .a5 8 41 2]
private lemma hop513_2_c0_ok : hop513_2_c0.all (checkHopEntry513 inWAt513_1) = true := by decide +kernel
private def hop513_2_c1 : List HopEntry513 := [.r3 8 53 [1,0,2,0,1,0], .b13 8 75 13, .a5 8 86 5, .b13 9 61 7, .a5 9 89 3, .r3 10 27 [1,0,2,0,1,0], .b13 10 76 3, .a5 11 26 2, .a5 11 32 1, .a5 11 41 2]
private lemma hop513_2_c1_ok : hop513_2_c1.all (checkHopEntry513 inWAt513_1) = true := by decide +kernel
private def hop513_2_c2 : List HopEntry513 := [.a5 12 67 3, .r3 13 19 [1,0,2,0,1,0], .a5 13 88 2, .a5 14 43 5, .a5 14 86 5]
private lemma hop513_2_c2_ok : hop513_2_c2.all (checkHopEntry513 inWAt513_1) = true := by decide +kernel
private lemma hop513_2_split : hop513_2_entries = hop513_2_c0 ++ hop513_2_c1 ++ hop513_2_c2 := by rfl
private lemma hop513_2_all_ok : hop513_2_entries.all (checkHopEntry513 inWAt513_1) = true := by
  rw [hop513_2_split]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨hop513_2_c0_ok, hop513_2_c1_ok⟩, hop513_2_c2_ok⟩
private lemma hop513_2_cover :
    ((List.range 15).all fun s5 => (List.range 91).all fun s13 =>
      !inWAt513_2 s5 s13 || (inWAt513_1 s5 s13 || hop513_2_entries.any (fun e => e.key == (s5, s13)))) = true := by decide +kernel
private lemma wAt513_2_sound {s5 s13 : ℕ} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWAt513_2 s5 s13 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)
    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop513_2_cover s5 (List.mem_range.mpr h5)) s13 (List.mem_range.mpr h13)
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with hprev | ⟨e, he_mem, hkey⟩
  · exact wAt513_1_sound h5 h13 hprev n v hvq hw hs h5e h13e
  · exact hopEntry513_sound (fun a b ha hb h' w hww hws h5' h13' => wAt513_1_sound ha hb h' n w hvq hww hws h5' h13')
      (List.all_eq_true.mp hop513_2_all_ok e he_mem) hvq v hw hs (by rw [hkey]; exact h5e) (by rw [hkey]; exact h13e)

def wRow513_3 (s5 : ℕ) : ℕ :=
  match s5 with
  | 0 => 2475880078570760549798248415
  | 1 => 2475880078570760549798248447
  | 2 => 2475880078570760549798247423
  | 3 => 2475880078570760549798248447
  | 4 => 2456461705143242371389980671
  | 5 => 2474671152751145920589987711
  | 6 => 2475880078570760549798248447
  | 7 => 2475273254477711800388288511
  | 8 => 2475880078570689356420349951
  | 9 => 2475880078498702955760320511
  | 10 => 2475878897979139832386945023
  | 11 => 2475880078570760515438510079
  | 12 => 2475880078570760549798248447
  | 13 => 2475880078570760549798117375
  | 14 => 2475880078569634649891405821
  | _ => 0
def inWAt513_3 (s5 s13 : ℕ) : Bool := (wRow513_3 s5).testBit s13
private def hop513_3_entries : List HopEntry513 := [
  .r3 0 82 [1,0,3,0,1,0],
  .a5 1 75 0,
  .r3 4 31 [1,2,2,1,1,3],
  .a5 6 54 4,
  .a5 7 75 0,
  .r3 8 78 [3,0,2,0,2,0],
  .r3 11 31 [1,0,2,0,1,0],
  .r3 12 58 [1,0,2,0,1,0],
  .r3 14 39 [1,0,3,0,1,0],
  .r3 14 74 [3,0,2,0,2,0]
]
private def hop513_3_c0 : List HopEntry513 := [.r3 0 82 [1,0,3,0,1,0], .a5 1 75 0, .r3 4 31 [1,2,2,1,1,3], .a5 6 54 4, .a5 7 75 0, .r3 8 78 [3,0,2,0,2,0], .r3 11 31 [1,0,2,0,1,0], .r3 12 58 [1,0,2,0,1,0], .r3 14 39 [1,0,3,0,1,0], .r3 14 74 [3,0,2,0,2,0]]
private lemma hop513_3_c0_ok : hop513_3_c0.all (checkHopEntry513 inWAt513_2) = true := by decide +kernel
private lemma hop513_3_split : hop513_3_entries = hop513_3_c0 := by rfl
private lemma hop513_3_all_ok : hop513_3_entries.all (checkHopEntry513 inWAt513_2) = true := by
  rw [hop513_3_split]
  exact hop513_3_c0_ok
private lemma hop513_3_cover :
    ((List.range 15).all fun s5 => (List.range 91).all fun s13 =>
      !inWAt513_3 s5 s13 || (inWAt513_2 s5 s13 || hop513_3_entries.any (fun e => e.key == (s5, s13)))) = true := by decide +kernel
private lemma wAt513_3_sound {s5 s13 : ℕ} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWAt513_3 s5 s13 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)
    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop513_3_cover s5 (List.mem_range.mpr h5)) s13 (List.mem_range.mpr h13)
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with hprev | ⟨e, he_mem, hkey⟩
  · exact wAt513_2_sound h5 h13 hprev n v hvq hw hs h5e h13e
  · exact hopEntry513_sound (fun a b ha hb h' w hww hws h5' h13' => wAt513_2_sound ha hb h' n w hvq hww hws h5' h13')
      (List.all_eq_true.mp hop513_3_all_ok e he_mem) hvq v hw hs (by rw [hkey]; exact h5e) (by rw [hkey]; exact h13e)

def wRow513_4 (s5 : ℕ) : ℕ :=
  match s5 with
  | 0 => 2475880078570760549798248447
  | 1 => 2475880078570760549798248447
  | 2 => 2475880078570760549798247423
  | 3 => 2475880078570760549798248447
  | 4 => 2456537265456926483002949631
  | 5 => 2474671152751145920589987839
  | 6 => 2475880078570760549798248447
  | 7 => 2475273254477711800388288511
  | 8 => 2475880078570689906176163839
  | 9 => 2475880078498702955760320511
  | 10 => 2475878897979139832386945023
  | 11 => 2475880078570760515438510079
  | 12 => 2475880078570760549798248447
  | 13 => 2475880078570760549798117375
  | 14 => 2475880078569634649891405821
  | _ => 0
def inWAt513_4 (s5 s13 : ℕ) : Bool := (wRow513_4 s5).testBit s13
private def hop513_4_entries : List HopEntry513 := [
  .a5 0 5 0,
  .a5 4 57 4,
  .a5 4 61 4,
  .a5 4 76 2,
  .r3 5 7 [1,0,2,0,1,0],
  .r3 8 39 [1,0,2,0,1,0]
]
private def hop513_4_c0 : List HopEntry513 := [.a5 0 5 0, .a5 4 57 4, .a5 4 61 4, .a5 4 76 2, .r3 5 7 [1,0,2,0,1,0], .r3 8 39 [1,0,2,0,1,0]]
private lemma hop513_4_c0_ok : hop513_4_c0.all (checkHopEntry513 inWAt513_3) = true := by decide +kernel
private lemma hop513_4_split : hop513_4_entries = hop513_4_c0 := by rfl
private lemma hop513_4_all_ok : hop513_4_entries.all (checkHopEntry513 inWAt513_3) = true := by
  rw [hop513_4_split]
  exact hop513_4_c0_ok
private lemma hop513_4_cover :
    ((List.range 15).all fun s5 => (List.range 91).all fun s13 =>
      !inWAt513_4 s5 s13 || (inWAt513_3 s5 s13 || hop513_4_entries.any (fun e => e.key == (s5, s13)))) = true := by decide +kernel
private lemma wAt513_4_sound {s5 s13 : ℕ} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWAt513_4 s5 s13 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)
    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hop513_4_cover s5 (List.mem_range.mpr h5)) s13 (List.mem_range.mpr h13)
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with hprev | ⟨e, he_mem, hkey⟩
  · exact wAt513_3_sound h5 h13 hprev n v hvq hw hs h5e h13e
  · exact hopEntry513_sound (fun a b ha hb h' w hww hws h5' h13' => wAt513_3_sound ha hb h' n w hvq hww hws h5' h13')
      (List.all_eq_true.mp hop513_4_all_ok e he_mem) hvq v hw hs (by rw [hkey]; exact h5e) (by rw [hkey]; exact h13e)

def inWStar513 : ℕ → ℕ → Bool := inWAt513_4
def b14List : List (ℕ × ℕ) := [(2,10),(4,84),(5,25),(5,80),(7,71),(7,79),(8,38),(8,46),(9,56),(10,70),(11,35),(13,17),(14,1),(14,50)]

lemma wStar513_or_b14 :
    ((List.range 15).all fun s5 => (List.range 91).all fun s13 => inWStar513 s5 s13 || b14List.contains (s5, s13)) = true := by
  decide +kernel

theorem wStar513_sound {s5 s13 : ℕ} (h5 : s5 < 15) (h13 : s13 < 91) (hin : inWStar513 s5 s13 = true)
    (n : ℕ) (v : ℤ × ℤ × ℤ) (hvq : stateValid513 n)
    (hw : 0 ≤ v.2.2 ∧ v.2.2 ≤ v.2.1 ∧ v.2.1 ≤ v.1)
    (hs : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (6 * (n : ℤ) + 1))
    (h5e : canonProjIntP 5 v = (states5List.getD s5 zeroStateData).sigma)
    (h13e : canonProjIntP 13 v = (states13List.getD s13 zeroStateData).sigma) : Conjecture5At 3 n :=
  wAt513_4_sound h5 h13 hin n v hvq hw hs h5e h13e

end OeisA160324.SplitWalk513
