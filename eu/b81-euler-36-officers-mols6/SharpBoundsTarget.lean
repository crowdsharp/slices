import Mathlib.Data.Int.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Tarry's theorem: `6` is not a sum of two integer squares, and `N(6) = 1 ≤ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ 6 ∧ (1 : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

private theorem squareResidue (a : ℤ) : a^2 % 9 = 0 ∨ a^2 % 9 = 1 ∨
    a^2 % 9 = 4 ∨ a^2 % 9 = 7 := by
  rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ a % 9 := Int.emod_nonneg _ (by decide)
  have h9 : a % 9 < 9 := Int.emod_lt_of_pos _ (by decide)
  interval_cases h : a % 9 <;> norm_num [h]

theorem target_bound : target_pred (1 : ℝ) := by
  intro a b
  refine ⟨?_,le_rfl⟩
  intro h
  have hm := congrArg (fun z : ℤ => z % 9) h
  change (a^2 + b^2) % 9 = 6 at hm
  rw [Int.add_emod] at hm
  rcases squareResidue a with ha | ha | ha | ha <;>
    rcases squareResidue b with hb | hb | hb | hb <;> norm_num [ha,hb] at hm

end SharpBounds

#print axioms SharpBounds.target_bound
