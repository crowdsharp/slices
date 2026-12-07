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

/-- Airtight Mathlib-bound spec: for every `n ≥ 6`, any solution to `n! + 1 = m²` satisfies
    `m² ≡ 1 (mod 720)` (exact modulus `M = 720 = 6!`). -/
def B24BrocardModObstructionN8Bound (M : ℝ) : Prop :=
  M = 720 ∧ ∀ n m : ℕ, 6 ≤ n → Nat.factorial n + 1 = m ^ 2 → m ^ 2 % 720 = 1

end SharpBounds
namespace SharpBounds
theorem target_bound : B24BrocardModObstructionN8Bound 720 := by
  refine ⟨rfl,?_⟩
  intro n m hn he
  have d : 720 ∣ n.factorial := (show (6:ℕ).factorial ∣ n.factorial from Nat.factorial_dvd_factorial hn)
  rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd d]

end SharpBounds
#print axioms SharpBounds.target_bound
