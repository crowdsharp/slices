import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Euler-Characteristic Drop Under Howie's Single-2-Cell Deletion (Δχ = C = 1) (`whitehead-subcomplex-euler-shift`):
    Exact Euler-characteristic drop 1 in Howie's reduction of the compact Whitehead Asphericity Conjecture. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (V E F : ℤ), ((V - E + F : ℤ) : ℝ) - ((V - E + (F - 1) : ℤ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro V E F
  push_cast
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
