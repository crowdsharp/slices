import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Squarefree

namespace SharpBounds

/-- Smallest Squarefree d ≥ 2 With No Solution to Negative Pell's Equation x² − d y² = −1 (Narrow ≠ Wide Class Group) (`min {d >= 2 squarefree : forall x y : Z, x^2 - d * y^2 != -1} = C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ d : ℕ, 2 ≤ d → Squarefree d → (d : ℝ) < C → ∃ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = -1) ∧ ∃ d : ℕ, 2 ≤ d ∧ Squarefree d ∧ (d : ℝ) ≤ C ∧ ∀ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 ≠ -1

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (3 : ℝ) := by
  constructor
  · intro D hD _ h
    have h' : D < 3 := by exact_mod_cast h
    have h2 : D = 2 := by omega
    subst D
    exact ⟨1,1,by norm_num⟩
  · refine ⟨3,by norm_num,by decide +kernel,le_rfl,?_⟩
    intro x y h
    have h0 : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
    have h1 : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    have hq : x^2 % 3 = 2 := by
      change x^2 - 3*y^2 = -1 at h
      have hh : x^2 = 3*y^2-1 := by omega
      rw [hh, sub_eq_add_neg, add_comm, Int.add_mul_emod_self_left]
      norm_num
    rw [pow_two, Int.mul_emod] at hq
    interval_cases (x % 3) <;> norm_num at hq
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
