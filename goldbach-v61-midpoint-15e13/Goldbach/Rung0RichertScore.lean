import Goldbach.Rung0RichertSums

/-! Numerical two-component Richert score, before square and common-factor
deletions. Positivity here does not assert squarefreeness or the main targets. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting ProductCRT

def richertScore (M c r L : ℕ) (A K : ℝ) : ℝ :=
  ∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
    (1-(richert A (6*t+r)+richert A (M-c*(6*t+r)))/K)

theorem richertScore_eq (M c r L : ℕ) (A K : ℝ) :
    richertScore M c r L A K =
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c 6 r) : ℝ)-
      (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
        (richert A (6*t+r)+richert A (M-c*(6*t+r))))/K := by
  rw [richertScore,Finset.sum_sub_distrib,← Finset.sum_div]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,survivorSet_card]

theorem numerical_two_component_penalty (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 83331 ≤ L)
    {A : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
      (richert A (6*t+r)+richert A (M-c*(6*t+r)))) ≤
      (114/125 : ℝ)*((L : ℝ)*goldbachDensity M primes.toFinset) := by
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

theorem numerical_score_lower (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 83331 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : 1 ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (87775/1000000 : ℝ) ≤ richertScore M c r L A K/((L : ℝ)*goldbachDensity M primes.toFinset) := by
  have hd := core_denominator_pos M L hL
  have hcp : ∀ p ∈ primes.toFinset, c.Coprime p := by
    rcases hc with rfl | rfl
    · exact fun p _ => Nat.coprime_one_left p
    · exact wheel_coprime_two
  have hcount := (le_div_iff₀ hd).mp
    (normalized_core_survivor_lower M c 6 r L hL hcp wheel_coprime_six hw)
  have hp := numerical_two_component_penalty M c r L hc hL hA hupper hw ha hb hcop
  have hn : (0 : ℝ) ≤ ∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
      (richert A (6*t+r)+richert A (M-c*(6*t+r))) :=
    Finset.sum_nonneg (fun t _ => add_nonneg (richert_nonneg _ _) (richert_nonneg _ _))
  have hk := div_le_self hn hK
  apply (le_div_iff₀ hd).mpr
  rw [richertScore_eq]
  nlinarith

end Rung0
end LogGridDP
end Goldbach
