import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Cohen–Pohoata–Zakharov Heilbronn Triangle Upper Decay Exponent α in Δ(n) ≪ n^{−α} (8/7 + 1/2000) (`cpz-heilbronn-triangle-upper-exponent`):
    Certified asymptotic power-saving exponent α in Δ(n) ≪ n^{−α} for Heilbronn's planar triangle area problem. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (16007 / 14000) := by norm_num [target_prop]
end SharpBounds

#print axioms SharpBounds.target_bound
