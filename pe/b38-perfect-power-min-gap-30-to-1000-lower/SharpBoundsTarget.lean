/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b38-perfect-power-min-gap-30-to-1000-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Minimum Gap |x^a − y^b| ≥ C Between Distinct Perfect Powers Inside [30, 1000] (`min_{30 <= x^a != y^b <= 1000, a,b >= 2} |x^a - y^b| >= C  (sharp min = 3 at |2^7 - 5^3| = 128 - 125)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y a b : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ a ∧ 2 ≤ b ∧ 30 ≤ x ^ a ∧ x ^ a ≤ 1000 ∧ 30 ≤ y ^ b ∧ y ^ b ≤ 1000 ∧ x ^ a ≠ y ^ b → C ≤ |((x ^ a : ℕ) : ℝ) - ((y ^ b : ℕ) : ℝ)|

private def catalog : Array ℕ := #[
  32, 36, 49, 64, 81, 100, 121, 125, 128, 144, 169, 196, 216, 225,
  243, 256, 289, 324, 343, 361, 400, 441, 484, 512, 529, 576, 625, 676,
  729, 784, 841, 900, 961, 1000
]

private def rowIndex : Array ℕ := #[
  0, 0, 0, 0, 3, 8, 15, 23, 0, 0, 4, 14, 28, 0,
  0, 0, 0, 3, 15, 0, 0, 0, 0, 0, 0, 7, 26, 0,
  0, 0, 0, 0, 1, 12, 0, 0, 0, 0, 0, 0, 2, 18,
  0, 0, 0, 0, 0, 0, 3, 23, 0, 0, 0, 0, 0, 0,
  4, 28, 0, 0, 0, 0, 0, 0, 5, 33, 0, 0, 0, 0,
  0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0,
  0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 11, 0,
  0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0,
  15, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0,
  0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0,
  0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 21, 0,
  0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0,
  24, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0,
  0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0,
  0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 29, 0,
  0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0,
  31, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0,
  0, 0
]

private def rowBase (i : ℕ) : ℕ := (i-0) / 8 + 2

private def rowExp (i : ℕ) : ℕ := 1 * ((i-0) % 8) + 2

private def rowSpec (i : ℕ) : Prop :=
  let value := rowBase i ^ rowExp i
  30 ≤ value ∧ value ≤ 1000 → rowIndex[i]! < catalog.size ∧ catalog[rowIndex[i]!]! = value

private def rowOK (i : ℕ) : Bool :=
  decide (let value := rowBase i ^ rowExp i
    30 ≤ value ∧ value ≤ 1000 → rowIndex[i]! < catalog.size ∧ catalog[rowIndex[i]!]! = value)

set_option maxRecDepth 4096 in
private theorem rows_valid : (List.range 240).all rowOK = true := by
  decide +kernel

private theorem row_checked (i : ℕ) (hi : i < 240) : rowSpec i := by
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

private theorem catalog_mem (b e : ℕ) (hb : 2 ≤ b ∧ b ≤ 31) (he : 2 ≤ e ∧ e ≤ 9) (hv : 30 ≤ b^e ∧ b^e ≤ 1000) :
    ∃ j : ℕ, j < catalog.size ∧ catalog[j]! = b^e := by
  let i := 0 + (b-2)*8 + (e-2)/1
  have hi : i < 240 := by dsimp [i]; omega
  have h₁ : rowBase i=b := by unfold rowBase; dsimp [i]; omega
  have h₂ : rowExp i=e := by unfold rowExp; dsimp [i]; omega
  have h := row_checked i hi
  unfold rowSpec at h
  rw [h₁,h₂] at h
  exact ⟨rowIndex[i]!,h hv⟩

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

private theorem bounds (b e : ℕ) (hb : 2 ≤ b) (he : 2 ≤ e) (hv : b^e ≤ 1000) :
    b ≤ 31 ∧ e ≤ 9 := by
  constructor
  · by_contra! hn
    have h₁ : (32:ℕ)^2 ≤ b^2 := Nat.pow_le_pow_left (by omega) _
    have h₂ : b^2 ≤ b^e := Nat.pow_le_pow_right (by omega) he
    norm_num at h₁
    omega
  · by_contra! hn
    have h₁ : (2:ℕ)^10 ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : (2:ℕ)^e ≤ b^e := Nat.pow_le_pow_left hb _
    norm_num at h₁
    omega

theorem target_bound : target_pred 3 := by
  intro x y a b h
  rcases h with ⟨hx,hy,ha,hb,hminx,hmaxx,hminy,hmaxy,hne⟩
  obtain ⟨hx',ha'⟩ := bounds x a hx ha hmaxx
  obtain ⟨hy',hb'⟩ := bounds y b hy hb hmaxy
  obtain ⟨i,hi,ei⟩ := catalog_mem x a ⟨hx,hx'⟩ ⟨ha,ha'⟩ ⟨hminx,hmaxx⟩
  obtain ⟨j,hj,ej⟩ := catalog_mem y b ⟨hy,hy'⟩ ⟨hb,hb'⟩ ⟨hminy,hmaxy⟩
  simpa only [ei,ej] using gap_bound i j hi hj (by simpa only [ei,ej] using hne)

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 3 := by
  have h' := h 5 2 3 7 (by decide)
  norm_num at h'
  exact h'

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
