import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Entanglement entropy of maximally entangled qutrit pair `Real.log 3 / Real.log 2 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 3
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (C ≤ Real.log d / Real.log 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (126797/80000) := by
  constructor
  · simp
  · have hp : (2:ℝ)^50508 ≤ (3:ℝ)^31867 := by exact_mod_cast (by decide +kernel : (2:ℕ)^50508 ≤ 3^31867)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow,Real.log_pow] at hl
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
    norm_num at hl ⊢
    nlinarith only [hl, Real.log_pos (by norm_num : (1:ℝ)<2)]
end SharpBounds

#print axioms SharpBounds.target_bound
