import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- `d`-cube Euler characteristic `∑_{k=0}^d (-1)^k * choose d k * 2^(d-k) ≥ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ d : ℕ, C ≤ ∑ k ∈ Finset.range (d + 1), ((-1 : ℝ) ^ k) * (Nat.choose d k : ℝ) * ((2 : ℝ) ^ (d - k))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro d
  apply le_of_eq
  symm
  have e := add_pow (-1:ℝ) 2 d
  rw [show (-1:ℝ)+2=1 by norm_num,one_pow] at e
  refine Eq.trans ?_ e.symm
  apply Finset.sum_congr rfl
  intro k _
  ring
end SharpBounds

#print axioms SharpBounds.target_bound
