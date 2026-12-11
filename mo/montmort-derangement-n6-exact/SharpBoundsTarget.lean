import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Number of Fixed-Point-Free Permutations on 6 Elements (!6 = 265) (`montmort-derangement-n6-exact`):
    Exact subfactorial count !6 = 265 of fixed-point-free permutations in S₆. -/
def dZ : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℤ) * (dZ (n + 1) + dZ n)

def target_prop (C : ℝ) : Prop :=
  C ≤ (dZ 6 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (265 : ℝ) := by
  have h : dZ 6 = 265 := by decide
  norm_num [target_prop, h]
end SharpBounds

#print axioms SharpBounds.target_bound
