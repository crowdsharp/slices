import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Threshold `N₀` (`N₀ = 7` exact) above which `n! + 1 = m²` forces `m % 7 = 1 ∨ m % 7 = 6`. -/
def target_pred (N₀ : ℝ) : Prop :=
  1 ≤ N₀ ∧ ∀ n m : ℕ, N₀ ≤ (n : ℝ) → Nat.factorial n + 1 = m ^ 2 → m % 7 = 1 ∨ m % 7 = 6

end SharpBounds
namespace SharpBounds
theorem target_bound : target_pred 6 := by
  refine ⟨by norm_num,?_⟩
  intro n m hn he
  have h6 : 6 ≤ n := by exact_mod_cast hn
  by_cases hh : n=6
  · subst n
    have e := congrArg Nat.sqrt he
    rw [Nat.sqrt_eq'] at e
    have h27 : ((6:ℕ).factorial+1).sqrt = 26 := by decide +kernel
    rw [h27] at e
    subst m
    exact False.elim ((by decide : (6:ℕ).factorial+1 ≠ 26^2) he)
  have d := Nat.dvd_factorial (by decide : 0<7) (show 7≤n by omega)
  have z : m^2%7=1 := by rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd d]
  have tab : ∀ i ∈ Finset.range 7, i^2%7=1 → i=1 ∨ i=6 := by decide
  exact tab (m%7) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) (by rwa [← Nat.pow_mod])
end SharpBounds
#print axioms SharpBounds.target_bound
