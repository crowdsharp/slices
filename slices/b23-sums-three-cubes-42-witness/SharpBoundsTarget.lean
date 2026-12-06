/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-sums-three-cubes-42-witness/ (exclude .lake/) -/

import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace SharpBounds

/-- Booker–Sutherland (2019) certified integer representation `x³ + y³ + z³ = 42` (`C = 42` exact). -/
def B23SumsThreeCubes42WitnessBound (C : ℝ) : Prop :=
  C = 42 ∧ ∃ x y z : ℤ, (x : ℝ) ^ 3 + (y : ℝ) ^ 3 + (z : ℝ) ^ 3 = C ∧ x ^ 3 + y ^ 3 + z ^ 3 = 42

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23SumsThreeCubes42WitnessBound (42 : ℝ) := by
  refine ⟨rfl, -80538738812075974, 80435758145817515, 12602123297335631, ?_, ?_⟩ <;> norm_num

#print axioms SharpBounds.target_bound
