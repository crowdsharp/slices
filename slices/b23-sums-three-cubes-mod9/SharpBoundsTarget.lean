/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-sums-three-cubes-mod9/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
namespace SharpBounds

/-- Airtight Mathlib-bound spec: no integer `n ≡ 4` or `5 (mod 9)` is a sum of three integer cubes. -/
def B23SumsThreeCubesMod9Bound (M : ℝ) : Prop :=
  M = 9 ∧ ∀ n x y z : ℤ, (n % 9 = 4 ∨ n % 9 = 5) → x ^ 3 + y ^ 3 + z ^ 3 ≠ n

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23SumsThreeCubesMod9Bound (9 : ℝ) := by
  refine ⟨rfl, ?_⟩
  have cube (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
    have h0 := Int.emod_nonneg x (by decide : (9 : ℤ) ≠ 0)
    have h9 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 9)
    have he : (x % 9) ^ 3 % 9 = x ^ 3 % 9 := (Int.mod_modEq x 9).pow 3
    rw [← he]
    interval_cases (x % 9) <;> decide
  intro n x y z hn h
  have hm := congrArg (fun t : ℤ => t % 9) h
  change (x ^ 3 + y ^ 3 + z ^ 3) % 9 = n % 9 at hm
  rw [Int.add_emod (x ^ 3 + y ^ 3), Int.add_emod (x ^ 3)] at hm
  rcases cube x with hx | hx | hx <;> rcases cube y with hy | hy | hy <;>
    rcases cube z with hz | hz | hz <;> rcases hn with hn | hn <;>
    norm_num [hx, hy, hz, hn] at hm

#print axioms SharpBounds.target_bound
