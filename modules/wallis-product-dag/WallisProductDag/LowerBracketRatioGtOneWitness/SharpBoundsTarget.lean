import WallisProductDag.Specs
import Mathlib.Tactic.Linarith
namespace WallisProductDag.LowerBracketRatioGtOneWitness
open WallisProductDag.Specs
theorem lower_bracket_ratio_ok : LowerBracketRatioGtOneWitnessSpec := by
  intro n
  have h : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
  apply (lt_div_iff₀ (by nlinarith)).2
  linarith
#print axioms lower_bracket_ratio_ok
end WallisProductDag.LowerBracketRatioGtOneWitness
