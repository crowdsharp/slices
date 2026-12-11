/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b39-gauss-3d-sphere-lattice-error-r1-to-12-upper/ (exclude .lake/) -/

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- 3D Gauss Sphere Remainder Ratio max_{1≤R≤12} |N₃(R) − (4/3)π R³| / R² ≤ C (`max_{1 <= R <= 12} |#{(x,y,z) in Z^3 : x^2+y^2+z^2<=R^2} - (4/3)*pi*R^3| / R^2 <= C  (7 - 4*pi/3 = 2.811210...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R ∧ R ≤ 12 → |(((((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ))).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 ≤ (R : ℤ) ^ 2)).card : ℕ) : ℝ) - (4 / 3) * Real.pi * (R : ℝ) ^ 3)| ≤ C * ((R : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds

private def ball (r : ℕ) :=
  let I := Finset.Icc (-(r:ℤ)) r
  ((I ×ˢ (I ×ˢ I)).filter (fun p => p.1^2+p.2.1^2+p.2.2^2 ≤ (r:ℤ)^2)).card

private theorem ball_rows (r : ℕ) :
    let I := Finset.Icc (-(r:ℤ)) r
    ball r = ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I, (if x^2+y^2+z^2 ≤ (r:ℤ)^2 then 1 else 0) := by
  dsimp only [ball]
  rw [Finset.card_filter,Finset.sum_product]
  simp_rw [Finset.sum_product]

set_option maxRecDepth 4000 in
private theorem count_1 : ball 1 = 7 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_2 : ball 2 = 33 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_3 : ball 3 = 123 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_4 : ball 4 = 257 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_5 : ball 5 = 515 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_6 : ball 6 = 925 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_7 : ball 7 = 1419 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_8 : ball 8 = 2109 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_9 : ball 9 = 3071 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_10 : ball 10 = 4169 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_11 : ball 11 = 5575 := by
  rw [ball_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_12 : ball 12 = 7153 := by
  rw [ball_rows]
  decide

theorem target_bound : target_pred (843362938564082704616/300000000000000000000) := by
  intro r ⟨hr,hr'⟩
  change |(ball r:ℝ) - (4/3:ℝ)*Real.pi*(r:ℝ)^3| ≤ _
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
  all_goals
    rw [abs_le]
    norm_num
    constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

end SharpBounds
set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
