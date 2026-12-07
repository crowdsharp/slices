module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum

/-! Positivity for the locked CrowdSharp statement. -/

public section

namespace SharpBounds

def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (k : ℕ), 2 ≤ k → 0 < (C * Real.log (k : ℝ)) ^ k

theorem target_bound : target_pred 1 := by
  refine ⟨le_rfl, ?_⟩
  intro k hk
  rw [one_mul]
  apply pow_pos (Real.log_pos ?_)
  exact_mod_cast (show 1 < k by omega)

end SharpBounds

#print axioms SharpBounds.target_bound
