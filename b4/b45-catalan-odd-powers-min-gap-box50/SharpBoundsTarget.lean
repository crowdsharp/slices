/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b45-catalan-odd-powers-min-gap-box50/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Mihăilescu Odd-Exponent Power Separation min_{2≤a,b≤50, p,q∈{3,5,7,9,11}, a^p≠b^q} |a^p − b^q| ≥ C (Exact 3) (`min_{2 <= a,b <= 50, p,q in {3,5,7,9,11}, a^p != b^q} |a^p - b^q| >= C  (2 -> sharp 3 at |2^7 - 5^3|)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 2 50, ∀ b ∈ Finset.Icc 2 50, ∀ p ∈ ({3, 5, 7, 9, 11} : Finset ℕ), ∀ q ∈ ({3, 5, 7, 9, 11} : Finset ℕ), a ^ p ≠ b ^ q → C ≤ |((a ^ p : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)|

private def catalog : Array ℕ := #[
  8, 27, 32, 64, 125, 128, 216, 243, 343, 512, 729, 1000, 1024, 1331,
  1728, 2048, 2187, 2197, 2744, 3125, 3375, 4096, 4913, 5832, 6859, 7776, 8000, 9261,
  10648, 12167, 13824, 15625, 16384, 16807, 17576, 19683, 21952, 24389, 27000, 29791, 32768, 35937,
  39304, 42875, 46656, 50653, 54872, 59049, 59319, 64000, 68921, 74088, 78125, 79507, 85184, 91125,
  97336, 100000, 103823, 110592, 117649, 125000, 161051, 177147, 248832, 262144, 279936, 371293, 537824, 759375,
  823543, 1048576, 1419857, 1889568, 1953125, 2097152, 2476099, 3200000, 4084101, 4194304, 4782969, 5153632, 6436343, 7962624,
  9765625, 10000000, 10077696, 11881376, 14348907, 17210368, 19487171, 20511149, 24300000, 28629151, 33554432, 35831808, 39135393, 40353607,
  45435424, 48828125, 52521875, 60466176, 62748517, 69343957, 79235168, 90224199, 102400000, 105413504, 115856201, 130691232, 134217728, 147008443,
  164916224, 170859375, 184528125, 205962976, 229345007, 254803968, 268435456, 282475249, 312500000, 362797056, 387420489, 410338673, 612220032, 893871739,
  1000000000, 1280000000, 1801088541, 1977326743, 2357947691, 2494357888, 3404825447, 4586471424, 5159780352, 6103515625, 8031810176, 8589934592, 10460353203, 10604499373,
  13492928512, 17249876309, 20661046784, 21870000000, 27512614111, 31381059609, 34359738368, 38443359375, 42618442977, 52523350144, 64339296875, 68719476736, 78364164096, 94931877133,
  100000000000, 114415582592, 118587876497, 137231006679, 163840000000, 194754273881, 198359290368, 230539333248, 271818611107, 285311670611, 319277809664, 322687697779, 373669453125, 435817657216,
  506623120463, 512000000000, 587068342272, 678223072849, 743008370688, 781250000000, 794280046581, 1207269217792, 1792160394037, 1801152661463, 2641807540224, 3814697265625, 4049565169664, 5429503678976,
  7625597484987, 8649755859375, 10578455953408, 14507145975869, 17592186044416, 19683000000000, 26439622160671, 34271896307633, 35184372088832, 46411484401953, 60716992766464, 64268410079232, 78815638671875, 101559956668416,
  116490258898219, 129961739795077, 165216101262848, 204800000000000, 208728361158759, 262144000000000, 327381934393961, 350277500542221, 406671383849472, 502592611936843, 584318301411328, 618121839509504, 756680642578125, 922190162669056,
  952809757913927, 1119130473102767, 1352605460594688, 1521681143169024, 1628413597910449, 1953125000000000, 2384185791015625, 3670344486987776, 5559060566555523, 8293509467471872, 12200509765705829, 17714700000000000, 25408476896404831, 36028797018963968,
  50542106513726817, 70188843638032384, 96549157373046875, 131621703842267136, 177917621779460413, 238572050223552512, 317475837322472439, 419430400000000000, 550329031716248441, 717368321110468608, 929293739471222707, 1196683881290399744, 1532278301220703125, 1951354384207722496,
  2472159215084012303, 3116402981210161152, 3909821048582988049, 4882812500000000000
]

private def rowIndex : Array ℕ := #[
  0, 2, 5, 9, 15, 1, 7, 16, 35, 63, 3, 12, 32, 65,
  79, 4, 19, 52, 74, 99, 6, 25, 66, 86, 121, 8, 33, 70,
  97, 129, 9, 40, 75, 110, 137, 10, 47, 80, 122, 145, 11, 57,
  85, 126, 154, 13, 62, 90, 130, 163, 14, 64, 95, 134, 172, 17,
  67, 102, 139, 176, 18, 68, 107, 142, 180, 20, 69, 113, 147, 183,
  21, 71, 118, 151, 186, 22, 72, 123, 156, 189, 23, 73, 124, 160,
  193, 24, 76, 125, 165, 196, 26, 77, 127, 169, 199, 27, 78, 128,
  174, 203, 28, 81, 131, 175, 206, 29, 82, 132, 177, 210, 30, 83,
  133, 178, 213, 31, 84, 135, 179, 216, 34, 87, 136, 181, 217, 35,
  88, 138, 182, 218, 36, 89, 140, 184, 219, 37, 91, 141, 185, 220,
  38, 92, 143, 187, 221, 39, 93, 144, 188, 222, 40, 94, 146, 190,
  223, 41, 96, 148, 191, 224, 42, 98, 149, 192, 225, 43, 100, 150,
  194, 226, 44, 101, 152, 195, 227, 45, 103, 153, 197, 228, 46, 104,
  155, 198, 229, 48, 105, 157, 200, 230, 49, 106, 158, 201, 231, 50,
  108, 159, 202, 232, 51, 109, 161, 204, 233, 53, 111, 162, 205, 234,
  54, 112, 164, 207, 235, 55, 114, 166, 208, 236, 56, 115, 167, 209,
  237, 58, 116, 168, 211, 238, 59, 117, 170, 212, 239, 60, 119, 171,
  214, 240, 61, 120, 173, 215, 241
]

private def rowBase (i : ℕ) : ℕ := (i-0) / 5 + 2

private def rowExp (i : ℕ) : ℕ := 2 * ((i-0) % 5) + 3

private def rowSpec (i : ℕ) : Prop :=
  let value := rowBase i ^ rowExp i
  rowIndex[i]! < catalog.size ∧ catalog[rowIndex[i]!]! = value

private def rowOK (i : ℕ) : Bool :=
  decide (let value := rowBase i ^ rowExp i
    rowIndex[i]! < catalog.size ∧ catalog[rowIndex[i]!]! = value)

set_option maxRecDepth 4096 in
private theorem rows_valid : (List.range 245).all rowOK = true := by
  decide +kernel

private theorem row_checked (i : ℕ) (hi : i < 245) : rowSpec i := by
  have h := List.all_eq_true.mp rows_valid i (List.mem_range.mpr hi)
  unfold rowSpec
  exact of_decide_eq_true h

private def adjOK (i : ℕ) : Bool := decide (catalog[i]! + 3 ≤ catalog[i+1]!)

set_option maxRecDepth 4096 in
private theorem adj_valid : (List.range (catalog.size-1)).all adjOK = true := by
  decide +kernel

private theorem adjacent (i : ℕ) (hi : i+1 < catalog.size) : catalog[i]! + 3 ≤ catalog[i+1]! := by
  have h := List.all_eq_true.mp adj_valid i (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

private theorem separated (i j : ℕ) (hij : i < j) (hj : j < catalog.size) :
    catalog[i]! + 3 ≤ catalog[j]! := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := adjacent j hj
    by_cases he : i=j
    · subst i
      exact hstep
    · have h := ih (by omega) (by omega)
      omega

private theorem catalog_mem (b e : ℕ) (hb : 2 ≤ b ∧ b ≤ 50) (he : 3 ≤ e ∧ e ≤ 11) (modE : e % 2 = 1) :
    ∃ j : ℕ, j < catalog.size ∧ catalog[j]! = b^e := by
  let i := 0 + (b-2)*5 + (e-3)/2
  have hi : i < 245 := by dsimp [i]; omega
  have h₁ : rowBase i=b := by unfold rowBase; dsimp [i]; omega
  have h₂ : rowExp i=e := by unfold rowExp; dsimp [i]; omega
  have h := row_checked i hi
  unfold rowSpec at h
  rw [h₁,h₂] at h
  exact ⟨rowIndex[i]!,h⟩

private theorem gap_bound (i j : ℕ) (hi : i < catalog.size) (hj : j < catalog.size)
    (hn : catalog[i]! ≠ catalog[j]!) :
    3 ≤ |(catalog[i]! : ℝ) - (catalog[j]! : ℝ)| := by
  rcases lt_or_gt_of_ne (fun he : i=j => hn (he ▸ rfl)) with h | h
  · have hg : (catalog[i]! : ℝ) + 3 ≤ (catalog[j]! : ℝ) := by
      exact_mod_cast separated i j h hj
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hg : (catalog[j]! : ℝ) + 3 ≤ (catalog[i]! : ℝ) := by
      exact_mod_cast separated j i h hi
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem target_bound : target_pred 3 := by
  intro a ha b hb p hp q hq hne
  have exponents (e : ℕ) (he : e ∈ ({3,5,7,9,11} : Finset ℕ)) :
      (3 ≤ e ∧ e ≤ 11) ∧ e%2=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨i,hi,ei⟩ := catalog_mem a p (Finset.mem_Icc.mp ha) (exponents p hp).1 (exponents p hp).2
  obtain ⟨j,hj,ej⟩ := catalog_mem b q (Finset.mem_Icc.mp hb) (exponents q hq).1 (exponents q hq).2
  simpa only [ei,ej] using gap_bound i j hi hj (by simpa only [ei,ej] using hne)

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 3 := by
  have h' := h 5 (by decide) 2 (by decide) 3 (by decide) 7 (by decide) (by decide)
  norm_num at h'
  exact h'

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
