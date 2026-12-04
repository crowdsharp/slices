import Goldbach.Rung0RichertRows

/-! Concrete finite Richert masses and the first-support one-component
budget. The cutoff restriction A<=log(1600) is explicit. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open FixedPoint RichertTicks SelbergCounting ArithmeticSupports

theorem richert_weight_sum {A : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) :
    (∑ p ∈ deletionSet, richertWeight A p) ≤ (38994128496167065/1000000000000000 : ℝ) := by
  rw [← deletionRows_sum]
  have h := tick_sum_upper deletionRows (fun row => richertWeight A row.1)
    (fun row => weightTicks scale row.2.lo) (by
      intro row hr
      have hs := deletionRows_sound hr
      exact row_weight_upper (by norm_num [scale]) hA hupper (by omega) hs.2)
  rw [weight_sum_ticks] at h
  exact h

theorem richert_reciprocal_sum {A : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) :
    (∑ p ∈ deletionSet, richertWeight A p/(p : ℝ)) ≤ (445931862517871/1000000000000000 : ℝ) := by
  rw [← deletionRows_sum]
  have h := tick_sum_upper deletionRows (fun row => richertWeight A row.1/(row.1 : ℝ))
    (reciprocalTicks scale) (by
      intro row hr
      have hs := deletionRows_sound hr
      exact row_reciprocal_upper (by norm_num [scale]) hA hupper hs.1 hs.2)
  rw [reciprocal_sum_ticks] at h
  exact h

theorem numerical_Richert_budget (M L : ℕ) (hL : 83331 ≤ L) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 1600) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset deletionSet L A W/
      ((L : ℝ)*goldbachDensity M primes.toFinset) ≤ (57/125 : ℝ) := by
  have h := richert_budget_normalized M L hL deletionSet
    (fun p hp => (deletionSet_valid p hp).1.pos) A W
  have hm := richert_reciprocal_sum hA hupper
  have hw := richert_weight_sum hA hupper
  linarith

theorem numerical_Richert_budget_raw (M L : ℕ) (hL : 83331 ≤ L) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 1600) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset deletionSet L A W ≤
      (57/125 : ℝ)*((L : ℝ)*goldbachDensity M primes.toFinset) :=
  (div_le_iff₀ (core_denominator_pos M L hL)).mp (numerical_Richert_budget M L hL hA hupper W)

theorem even_numerical_Richert_budget {N : ℕ} (hN : 1000000 ≤ N) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 1600) (W : ℕ → ℝ) :
    cappedRichertBudget N primes.toFinset deletionSet (evenLength N) A W/
      ((evenLength N : ℝ)*goldbachDensity N primes.toFinset) ≤ (57/125 : ℝ) :=
  numerical_Richert_budget N (evenLength N) (by have := evenLength_at_million hN; omega) hA hupper W

theorem odd_numerical_Richert_budget {N : ℕ} (hN : 1000000 ≤ N) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 1600) (W : ℕ → ℝ) :
    cappedRichertBudget N primes.toFinset deletionSet (oddLength N) A W/
      ((oddLength N : ℝ)*goldbachDensity N primes.toFinset) ≤ (57/125 : ℝ) :=
  numerical_Richert_budget N (oddLength N) (by have := oddLength_at_million hN; omega) hA hupper W

end Rung0
end LogGridDP
end Goldbach
