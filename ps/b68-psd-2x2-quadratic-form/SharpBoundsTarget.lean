import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ps/b68-psd-2x2-quadratic-form/ (exclude .lake/) -/


namespace SharpBounds

/-- 2×2 PSD Sylvester criterion: `a ≥ 0 ∧ d ≥ 0 ∧ b^2 ≤ a * d → C ≤ a*x^2 + 2*b*x*y + d*y^2` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b d x y : ℝ, 0 ≤ a → 0 ≤ d → b ^ 2 ≤ a * d → C ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2

theorem target_bound : target_pred (0) := by
  intro a b d x y ha hd hab
  rcases eq_or_lt_of_le ha with he | hp
  · subst a
    simp only [zero_mul] at hab
    have hb : b = 0 := sq_eq_zero_iff.mp (le_antisymm hab (sq_nonneg b))
    simpa only [hb, zero_mul, mul_zero, zero_add] using mul_nonneg hd (sq_nonneg y)
  · apply nonneg_of_mul_nonneg_left _ hp
    have h := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg y)
    nlinarith only [h, sq_nonneg (a * x + b * y)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
