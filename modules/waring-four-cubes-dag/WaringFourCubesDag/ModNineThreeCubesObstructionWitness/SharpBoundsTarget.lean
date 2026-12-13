import WaringFourCubesDag.Specs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace WaringFourCubesDag.ModNineThreeCubesObstructionWitness

private theorem cubeResidue (x : ℕ) : x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
  have hm : (x % 9) ^ 3 ≡ x ^ 3 [MOD 9] :=
    (show x % 9 ≡ x [MOD 9] by unfold Nat.ModEq; simp).pow 3
  change (x % 9)^3 % 9 = x^3 % 9 at hm
  rw [← hm]
  have hlt : x % 9 < 9 := Nat.mod_lt _ (by decide)
  generalize x % 9 = r at hlt ⊢
  interval_cases r <;> decide
theorem mod9_three_cubes_obstruction_ok : WaringFourCubesDag.Specs.ModNineThreeCubesObstructionWitnessSpec := by
  intro x y z
  rw [Nat.add_mod (x^3+y^3) (z^3) 9, Nat.add_mod (x^3) (y^3) 9]
  rcases cubeResidue x with h|h|h <;>
    rcases cubeResidue y with i|i|i <;>
    rcases cubeResidue z with j|j|j <;> simp [h,i,j]

end WaringFourCubesDag.ModNineThreeCubesObstructionWitness
