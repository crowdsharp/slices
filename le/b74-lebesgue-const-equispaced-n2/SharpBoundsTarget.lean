import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b74-lebesgue-const-equispaced-n2/ (exclude .lake/) -/


namespace SharpBounds

/-- Lebesgue constant for equispaced quadratic nodes `{-1, 0, 1}`: `|L₋₁(x)| + |L₀(x)| + |L₁(x)| ≤ C` (`5/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
    |x * (x - 1) / 2| + |1 - x ^ 2| + |x * (x + 1) / 2| ≤ C

theorem target_bound : target_pred (5/4) := by
  intro x hl hu
  have hm : 0 ≤ 1-x^2 := by
    nlinarith only [mul_nonneg (show 0≤1-x by linarith) (show 0≤1+x by linarith)]
  rw [abs_of_nonneg hm]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx (by linarith)) (by norm_num)),
      abs_of_nonneg (div_nonneg (mul_nonneg hx (by linarith)) (by norm_num))]
    nlinarith only [sq_nonneg (x-1/2)]
  · have hx' : x≤0 := le_of_not_ge hx
    rw [abs_of_nonneg (div_nonneg (mul_nonneg_of_nonpos_of_nonpos hx' (by linarith)) (by norm_num)),
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx' (by linarith)) (by norm_num))]
    nlinarith only [sq_nonneg (x+1/2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
