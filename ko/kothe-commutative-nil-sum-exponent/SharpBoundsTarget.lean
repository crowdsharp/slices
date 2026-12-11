import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Commutative Nilpotent-Sum Exponent for Index-2 Nilpotents ((a + b)^C = 0, Exact C = 3) (`kothe-commutative-nil-sum-exponent`):
    Exact nilpotency index C = 3 for a + b when a² = b² = 0 commute (failing for noncommuting matrices unless Köthe's conjecture holds for nil rings). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (3 : ℝ) ≤ C ∧ ∀ (R : Type) [CommRing R] (a b : R), a ^ 2 = 0 → b ^ 2 = 0 → (a + b) ^ 3 = 0

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  intro R _ a b ha hb
  calc
    _ = a^2*(a+3*b)+b^2*(3*a+b) := by ring
    _ = 0 := by simp [ha,hb]
end SharpBounds

#print axioms SharpBounds.target_bound
