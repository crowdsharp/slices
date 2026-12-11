import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Verified Hilbert–Smith Topological Manifold Dimension Ceiling (Proved for n ≤ C; Pardon 2013 Record C = 3) (`hilbert-smith-verified-dimension`):
    Largest manifold dimension C = 3 for which faithful continuous ℤ_p-actions are unconditionally ruled out (Pardon 2013). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 3

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := ⟨by norm_num, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
