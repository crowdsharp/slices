import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Classical Erdős–Szekeres Diagonal Ramsey Base (R(k, k) ≤ C^k, C = 4) (`w7-erdos-szekeres-ramsey-base`):
    Exact binomial baseline C = 4 from R(s, t) ≤ R(s-1, t) + R(s, t-1). -/
def target_pred (C : ℝ) : Prop := (4 : ℝ) ≤ C ∧ ∀ (k : ℕ), (Nat.choose (2 * k) k : ℝ) ≤ C ^ k

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := by
  refine ⟨le_rfl, fun k => ?_⟩
  have central : Nat.choose (2 * k) k ≤ 4 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    exact Nat.choose_le_two_pow (2 * k) k
  exact_mod_cast central
end SharpBounds

#print axioms SharpBounds.target_bound
