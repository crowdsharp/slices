import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Short-Interval Bounded Multiplicative Average Envelope (|(1/h) ∑ f(n)| ≤ C = 1) (`matomaki-radziwill-liouville-cap`):
    Sharp uniform bound C = 1 on short-interval averages of 1-bounded multiplicative functions, attained by f ≡ 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (f : ℕ → ℝ), (∀ n, |f n| ≤ 1) → ∀ x h : ℕ, 1 ≤ h →
    |(∑ n ∈ Finset.Ioc x (x + h), f n) / (h : ℝ)| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro f hf x h hh
  have bound : |∑ n ∈ Finset.Ioc x (x + h), f n| ≤ (h : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Finset.Ioc x (x+h), |f n| := Finset.abs_sum_le_sum_abs f _
      _ ≤ ∑ _n ∈ Finset.Ioc x (x+h), (1:ℝ) := Finset.sum_le_sum (fun n _ => hf n)
      _ = _ := by simp [nsmul_eq_mul]
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  rw [abs_div,abs_of_pos hp]
  exact (div_le_one hp).2 bound
end SharpBounds

#print axioms SharpBounds.target_bound
