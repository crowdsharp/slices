import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Solymosi Sum-Product Lower Exponent (max(|A+A|, |AA|) ≫ |A|^C / log, Solymosi 4/3) (`w7-solymosi-sum-product-exp`):
    Solymosi's ray-sum proof jumped past Elekes's 5/4 to 4/3; Erdős–Szemerédi conjecture C = 2 - ε. -/
def target_pred (C : ℝ) : Prop := C ≤ 2 ∧ (5 / 4 : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1558 / 1167) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
