import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Miller–Rabin 17-Round Soundness Bits (-log₂ 4^{-17}) (k = 17 rounds). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -Real.log (((1 : ℝ) / 4) ^ 17) / Real.log 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (34) := by
  unfold target_pred
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  rw [Real.log_pow, one_div, Real.log_inv, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  ring_nf <;> exact le_rfl
end SharpBounds

#print axioms SharpBounds.target_bound
