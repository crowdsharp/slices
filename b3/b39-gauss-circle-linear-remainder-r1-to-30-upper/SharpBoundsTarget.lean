/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b39-gauss-circle-linear-remainder-r1-to-30-upper/ (exclude .lake/) -/

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Gauss Circle Linear Remainder Ratio max_{1≤R≤30} |N(R) − π R²| / R ≤ C (`max_{1 <= R <= 30} |#{(x,y) in Z^2 : x^2+y^2<=R^2} - pi*R^2| / R <= C  (5 - pi = 1.858407... at R = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R ∧ R ≤ 30 → |(((((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 ≤ (R : ℤ) ^ 2)).card : ℕ) : ℝ) - Real.pi * (R : ℝ) ^ 2)| ≤ C * (R : ℝ)

end SharpBounds

namespace SharpBounds

private def disk (r : ℕ) :=
  ((Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (r : ℤ) ^ 2)).card

private theorem disk_rows (r : ℕ) : disk r =
    ∑ x ∈ Finset.Icc (-(r : ℤ)) r, ∑ y ∈ Finset.Icc (-(r : ℤ)) r,
      if x^2+y^2 ≤ (r : ℤ)^2 then 1 else 0 := by
  rw [disk, Finset.card_filter, Finset.sum_product]

private theorem count_1 : disk 1 = 5 := by
  rw [disk_rows]
  decide

private theorem count_2 : disk 2 = 13 := by
  rw [disk_rows]
  decide

private theorem count_3 : disk 3 = 29 := by
  rw [disk_rows]
  decide

private theorem count_4 : disk 4 = 49 := by
  rw [disk_rows]
  decide

private theorem count_5 : disk 5 = 81 := by
  rw [disk_rows]
  decide

private theorem count_6 : disk 6 = 113 := by
  rw [disk_rows]
  decide

private theorem count_7 : disk 7 = 149 := by
  rw [disk_rows]
  decide

private theorem count_8 : disk 8 = 197 := by
  rw [disk_rows]
  decide

private theorem count_9 : disk 9 = 253 := by
  rw [disk_rows]
  decide

private theorem count_10 : disk 10 = 317 := by
  rw [disk_rows]
  decide

private theorem count_11 : disk 11 = 377 := by
  rw [disk_rows]
  decide

private theorem count_12 : disk 12 = 441 := by
  rw [disk_rows]
  decide

private theorem count_13 : disk 13 = 529 := by
  rw [disk_rows]
  decide

private theorem count_14 : disk 14 = 613 := by
  rw [disk_rows]
  decide

private theorem count_15 : disk 15 = 709 := by
  rw [disk_rows]
  decide

private theorem count_16 : disk 16 = 797 := by
  rw [disk_rows]
  decide

private theorem count_17 : disk 17 = 901 := by
  rw [disk_rows]
  decide

private theorem count_18 : disk 18 = 1009 := by
  rw [disk_rows]
  decide

private theorem count_19 : disk 19 = 1129 := by
  rw [disk_rows]
  decide

private theorem count_20 : disk 20 = 1257 := by
  rw [disk_rows]
  decide

private theorem count_21 : disk 21 = 1373 := by
  rw [disk_rows]
  decide

private theorem count_22 : disk 22 = 1517 := by
  rw [disk_rows]
  decide

private theorem count_23 : disk 23 = 1653 := by
  rw [disk_rows]
  decide

private theorem count_24 : disk 24 = 1793 := by
  rw [disk_rows]
  decide

private theorem count_25 : disk 25 = 1961 := by
  rw [disk_rows]
  decide

private theorem count_26 : disk 26 = 2121 := by
  rw [disk_rows]
  decide

private theorem count_27 : disk 27 = 2289 := by
  rw [disk_rows]
  decide

private theorem count_28 : disk 28 = 2453 := by
  rw [disk_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_29 : disk 29 = 2629 := by
  rw [disk_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_30 : disk 30 = 2821 := by
  rw [disk_rows]
  decide

theorem target_bound : target_pred (185840734641020676154/100000000000000000000) := by
  intro r ⟨hr,hr'⟩
  change |(disk r : ℝ) - Real.pi * (r:ℝ)^2| ≤ _ * r
  interval_cases r <;> first
    | rw [count_1]
    | rw [count_2]
    | rw [count_3]
    | rw [count_4]
    | rw [count_5]
    | rw [count_6]
    | rw [count_7]
    | rw [count_8]
    | rw [count_9]
    | rw [count_10]
    | rw [count_11]
    | rw [count_12]
    | rw [count_13]
    | rw [count_14]
    | rw [count_15]
    | rw [count_16]
    | rw [count_17]
    | rw [count_18]
    | rw [count_19]
    | rw [count_20]
    | rw [count_21]
    | rw [count_22]
    | rw [count_23]
    | rw [count_24]
    | rw [count_25]
    | rw [count_26]
    | rw [count_27]
    | rw [count_28]
    | rw [count_29]
    | rw [count_30]
  all_goals
    rw [abs_le]
    norm_num
    constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]

end SharpBounds
set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
