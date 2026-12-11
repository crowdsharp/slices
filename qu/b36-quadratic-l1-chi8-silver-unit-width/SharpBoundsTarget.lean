import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

/- @donor: rational-enclosure-of-positive-width | Uses rational density on each side of a real to meet any positive width. -/
namespace RationalEnclosure

/-- Choose rationals from two open half-width intervals about the point. -/
theorem exists_bounds (x w : ℝ) (hw : 0 < w) :
    ∃ lo hi : ℚ, (lo : ℝ) ≤ x ∧ x ≤ hi ∧ (hi : ℝ) - lo ≤ w := by
  have hLeft : x - w / 2 < x := by
    linarith only [hw]
  have hRight : x < x + w / 2 := by
    linarith only [hw]
  obtain ⟨lo, hNearLeft, hLo⟩ := exists_rat_btwn hLeft
  obtain ⟨hi, hHi, hNearRight⟩ := exists_rat_btwn hRight
  refine ⟨lo, hi, hLo.le, hHi.le, ?_⟩
  linarith only [hNearLeft, hNearRight]

example : ∃ lo hi : ℚ, (lo : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ hi ∧
    (hi : ℝ) - lo ≤ (1 / 1000000000 : ℝ) := by
  apply exists_bounds
  norm_num

end RationalEnclosure
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under qu/b36-quadratic-l1-chi8-silver-unit-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified Rational Enclosure Width for Dirichlet L(1, χ₈) = log(1 + √2) / √2 ≈ 0.6232252 (`exists (lo hi : Q), lo <= log(1 + sqrt(2)) / sqrt(2) <= hi and hi - lo <= C  (L(1, chi_8) = 0.62322524...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ lo hi : ℚ, (lo : ℝ) ≤ Real.log (1 + Real.sqrt 2) / Real.sqrt 2 ∧ Real.log (1 + Real.sqrt 2) / Real.sqrt 2 ≤ (hi : ℝ) ∧ ((hi : ℝ) - (lo : ℝ)) ≤ C

theorem target_bound : target_pred (1/1000000000) := by
  exact RationalEnclosure.exists_bounds _ _ (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
