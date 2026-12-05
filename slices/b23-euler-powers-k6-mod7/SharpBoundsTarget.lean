/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-euler-powers-k6-mod7/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
namespace SharpBounds

/-- Airtight Mathlib-bound spec: every 6th power is congruent to `0` or `1` modulo `7`
    (Fermat's Little Theorem mod `7`). -/
def B23EulerPowersK6Mod7Bound (M : ℝ) : Prop :=
  M = 7 ∧ ∀ a : ℤ, a ^ 6 % 7 = 0 ∨ a ^ 6 % 7 = 1

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23EulerPowersK6Mod7Bound (7 : ℝ) := by
  refine ⟨rfl, ?_⟩
  intro a
  have h0 := Int.emod_nonneg a (by decide : (7 : ℤ) ≠ 0)
  have h7 := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 7)
  have he : (a % 7) ^ 6 % 7 = a ^ 6 % 7 := (Int.mod_modEq a 7).pow 6
  rw [← he]
  interval_cases (a % 7) <;> decide

#print axioms SharpBounds.target_bound
