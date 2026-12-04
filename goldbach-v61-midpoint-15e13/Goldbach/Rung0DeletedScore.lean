import Goldbach.Rung0ProductBudget

/-! Positive score after the actual product-square penalty, on the explicit
first-range parameter box. Target logarithmic caps remain separate. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting ProductCRT

theorem score_nineteen_tenths (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 83331 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 1600) (hK : (19/10 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (519775/1000000 : ℝ) ≤ richertScore M c r L A K/((L : ℝ)*goldbachDensity M primes.toFinset) := by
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
  have hk := div_le_div_of_nonneg_left hn (by norm_num : (0 : ℝ) < 19/10) hK
  apply (le_div_iff₀ hd).mpr
  rw [richertScore_eq]
  nlinarith


def deletedRichertScore (N c r L : ℕ) (A K : ℝ) : ℝ :=
  richertScore N c r L A K-
    ∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N c 6 r),
      productSquarePenalty (deletionPrimeWindow N primes.toFinset) (6*t+r) (N-c*(6*t+r))

theorem actual_product_penalty_normalized (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 3240000)
    (hc : c=1 ∨ c=2) (hL : 83331 ≤ L)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r)) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N c 6 r),
      productSquarePenalty (deletionPrimeWindow N primes.toFinset) (6*t+r) (N-c*(6*t+r)))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (259/500 : ℝ) := by
  have hP : ∀ p ∈ primes.toFinset, p.Prime ∧ 5 ≤ p := by simpa using primes_valid
  have hQ : ∀ p ∈ deletionPrimeWindow N primes.toFinset, p.Prime ∧ 5 ≤ p :=
    fun p hp => ⟨(mem_deletionPrimeWindow.mp hp).2.1,(mem_deletionPrimeWindow.mp hp).2.2.1⟩
  have hcp {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : c.Coprime p := by
    rcases hc with rfl | rfl
    · exact Nat.coprime_one_left p
    · exact two_coprime_prime_of_ge_five hp h5
  have h := phase_product_penalty_sum_bound N c 6 r L (by rcases hc with rfl | rfl <;> omega)
    hP (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    (fun p hp => hcp (hQ p hp).1 (hQ p hp).2)
    (fun p hp => six_coprime_prime (hQ p hp).1 (hQ p hp).2)
    (fun p hp => hcp (hP p hp).1 (hP p hp).2) wheel_coprime_six hw ha hb
  exact (div_le_div_of_nonneg_right h (core_denominator_pos N L hL).le).trans
    (phase_product_budget_normalized N c r L hN hupper hL (fun _ => 1) (fun _ => 1))

theorem deleted_score_lower (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 3240000)
    (hc : c=1 ∨ c=2) (hL : 83331 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hAlim : A ≤ Real.log 1600) (hK : (19/10 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (1775/1000000 : ℝ) ≤ deletedRichertScore N c r L A K/
      ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  rw [deletedRichertScore,sub_div]
  have hs := score_nineteen_tenths N c r L hc hL hA hAlim hK hw ha hb hcop
  have hp := actual_product_penalty_normalized N c r L hN hupper hc hL hw ha hb
  linarith

end Rung0
end LogGridDP
end Goldbach
