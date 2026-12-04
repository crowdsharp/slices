import Goldbach.Rung10RichertRows
import Goldbach.Rung10Level250

/-! Certified two-component Richert budget at A<=log(432000). -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung10
namespace Budget
open FixedPoint ArithmeticSupports SelbergCounting ProductCRT LogGridDP LogGridDP.Rung0
theorem richert_weight_sum {A : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 432000) :
    (∑ p ∈ deletionSet, richertWeight A p) ≤ (5779068136608708302/1000000000000000 : ℝ) := by
  rw [← deletionRows_sum]
  have h := tick_sum_upper deletionRows (fun row => richertWeight A row.1)
    (fun row => weightTicks scale row.2.lo) (by
      intro row hr
      have hs := deletionRows_sound hr
      exact row_weight_upper (by norm_num [scale]) hA hupper (by omega) hs.2)
  rw [weight_sum_ticks] at h
  exact h

theorem richert_reciprocal_sum {A : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 432000) :
    (∑ p ∈ deletionSet, richertWeight A p/(p : ℝ)) ≤ (491173398795682/1000000000000000 : ℝ) := by
  rw [← deletionRows_sum]
  have h := tick_sum_upper deletionRows (fun row => richertWeight A row.1/(row.1 : ℝ))
    (reciprocalTicks scale) (by
      intro row hr
      have hs := deletionRows_sound hr
      exact row_reciprocal_upper (by norm_num [scale]) hA hupper hs.1 hs.2)
  rw [reciprocal_sum_ticks] at h
  exact h

theorem numerical_Richert_budget (M L : ℕ) (hL : 8333333331 ≤ L) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 432000) :
    cappedRichertBudget M primes.toFinset deletionSet L A (fun _=>250)/
      ((L : ℝ)*goldbachDensity M primes.toFinset) ≤ (19/25 : ℝ) := by
  have h := level250_richert_budget_normalized M L hL deletionSet
    (fun p hp => (deletionSet_valid p hp).1.pos) A
  have hm := richert_reciprocal_sum hA hupper
  have hw := richert_weight_sum hA hupper
  linarith

theorem numerical_Richert_budget_raw (M L : ℕ) (hL : 8333333331 ≤ L) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 432000) :
    cappedRichertBudget M primes.toFinset deletionSet L A (fun _=>250) ≤
      (19/25 : ℝ)*((L : ℝ)*goldbachDensity M primes.toFinset) :=
  (div_le_iff₀ (core_denominator_pos M L (by omega))).mp (numerical_Richert_budget M L hL hA hupper)

theorem numerical_two_component_penalty (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 8333333331 ≤ L)
    {A : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 432000)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
      (richert A (6*t+r)+richert A (M-c*(6*t+r)))) ≤
      (38/25 : ℝ)*((L : ℝ)*goldbachDensity M primes.toFinset) := by
  classical
  have hcp {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : c.Coprime p := by
    rcases hc with rfl | rfl
    · exact Nat.coprime_one_left p
    · exact two_coprime_prime_of_ge_five hp h5
  have hP : ∀ p ∈ primes.toFinset, p.Prime ∧ 5 ≤ p := by simpa using primes_valid
  have h := goldbach_capped_richert_penalty_bound M c 6 r L hP
    (fun p hp => (deletionSet_valid p hp).1) deletionSet_disjoint (fun _ => 250) (by norm_num)
    (fun p hp => hcp (deletionSet_valid p hp).1 (deletionSet_valid p hp).2)
    (fun p hp => six_coprime_prime (deletionSet_valid p hp).1 (deletionSet_valid p hp).2)
    (fun p hp => hcp (hP p hp).1 (hP p hp).2) wheel_coprime_six hw hA
    (fun t ht => (ha t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (fun t ht => (hb t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne')
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).1
        hupper hp hlog)
    (by
      intro t ht p hp hlog
      exact positive_weight_factor_covered
        (Nat.coprime_mul_iff_left.mp (hcop t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).2
        hupper hp hlog)
  have hbnd := numerical_Richert_budget_raw M L hL hA hupper
  linarith

end Budget
end Rung10
end SourcePower
end Goldbach
