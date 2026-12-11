import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Small Sumset Doubling to Difference-Set Ratio (|A + A| ≤ K |A| ⇒ |A − A| ≤ C · K² |A|, C = 1) (`sumset-doubling-to-diffset-square-factor`):
    Exact prefactor C = 1 in |A - A| * |A| <= C * |A + A|^2. -/
def SumsetDoublingToDiffsetSquareFactorBound (C : ℝ) : Prop :=
  ∀ A : Finset ℤ,
    A.Nonempty →
    let sumA := (A.product A).image (fun p => p.1 + p.2)
    let diffA := (A.product A).image (fun p => p.1 - p.2)
    ((A.card * diffA.card : ℕ) : ℝ) ≤ C * (((sumA.card) ^ 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
open scoped Pointwise in
theorem target_bound : SumsetDoublingToDiffsetSquareFactorBound (1) := by
  intro A _
  have h := Finset.ruzsa_triangle_inequality_sub_add_add A A A
  rw [Nat.mul_comm (A-A).card, ← sq] at h
  dsimp only
  rw [one_mul]
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound
