import FeitThompsonRepunitsDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace FeitThompsonRepunitsDag.SmallOddPrimePairsShard31

private theorem prime_indices (p : ℕ) (h₀ : 3 ≤ p) (h₁ : p ≤ 31) (hp : Nat.Prime p) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
  interval_cases p <;> norm_num at hp <;> decide

theorem small_odd_pairs_ft_31_ok : FeitThompsonRepunitsDag.Specs.SmallOddPrimePairsShard31Spec := by
  intro p q hp hq h₀ h₁ h₂
  have hq₀ : 3 ≤ q := by omega
  have hp₀ : p ≤ 31 := by omega
  rcases prime_indices p h₀ hp₀ hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases prime_indices q hq₀ h₂ hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | omega

end FeitThompsonRepunitsDag.SmallOddPrimePairsShard31
