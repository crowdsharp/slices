import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Shor's algorithm period `ord_{15}(7) = 4`: `∃ r ≥ 1, (7 : ZMod 15)^r = 1 ∧ r ≤ C` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ ((7 : ZMod 15) ^ r = 1) ∧ (r : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4 : ℝ) :=
  ⟨4,by norm_num,by decide +kernel,by norm_num⟩

end SharpBounds

#print axioms SharpBounds.target_bound
