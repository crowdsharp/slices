import Goldbach.Range30mCosts

/-! Reuse the certified finite Richert masses with the sharper linear error. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace ThirtyMillion
open ArithmeticSupports SelbergCounting ProductCRT

theorem richert_budget_normalized (M L : ℕ) (hL : 833000 ≤ L) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) (A : ℝ) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset Q L A W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (∑ q ∈ Q, richertWeight A q/(q : ℝ))+
        (21/833000 : ℝ)*(∑ q ∈ Q, richertWeight A q) := by
  rw [cappedRichertBudget,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have h := mul_le_mul_of_nonneg_left
    (linear_cost M L q 1 hL (hQ q hq) (W q)) (richertWeight_nonneg A q)
  simp only [pow_one] at h
  convert h using 1 <;> ring

theorem numerical_Richert_budget (M L : ℕ) (hL : 833000 ≤ L) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 1600) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset deletionSet L A W/
      ((L : ℝ)*goldbachDensity M primes.toFinset) ≤ (447/1000 : ℝ) := by
  have h := richert_budget_normalized M L hL deletionSet
    (fun p hp => (deletionSet_valid p hp).1.pos) A W
  have hm := richert_reciprocal_sum hA hupper
  have hw := richert_weight_sum hA hupper
  linarith

theorem numerical_Richert_budget_raw (M L : ℕ) (hL : 833000 ≤ L) {A : ℝ}
    (hA : 0 < A) (hupper : A ≤ Real.log 1600) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset deletionSet L A W ≤
      (447/1000 : ℝ)*((L : ℝ)*goldbachDensity M primes.toFinset) :=
  (div_le_iff₀ (core_denominator_pos M L (by omega))).mp (numerical_Richert_budget M L hL hA hupper W)

theorem numerical_two_component_penalty (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 833000 ≤ L)
    {A : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
      (richert A (6*t+r)+richert A (M-c*(6*t+r)))) ≤
      (447/500 : ℝ)*((L : ℝ)*goldbachDensity M primes.toFinset) := by
  classical
  have hcp {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : c.Coprime p := by
    rcases hc with rfl | rfl
    · exact Nat.coprime_one_left p
    · exact two_coprime_prime_of_ge_five hp h5
  have hP : ∀ p ∈ primes.toFinset, p.Prime ∧ 5 ≤ p := by simpa using primes_valid
  have h := goldbach_capped_richert_penalty_bound M c 6 r L hP
    (fun p hp => (deletionSet_valid p hp).1) deletionSet_disjoint (fun _ => 1) (by simp)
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
  have hbnd := numerical_Richert_budget_raw M L hL hA hupper (fun _ => 1)
  linarith

end ThirtyMillion
end Rung0
end LogGridDP
end Goldbach
