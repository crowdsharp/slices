import Goldbach.HundredBProductBudget
import Goldbach.HundredBRichert

/-! Positive score after the actual product-square penalty, on the explicit
hundred-billion parameter box. Target logarithmic caps remain separate. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
namespace HundredBillion
open ArithmeticSupports SelbergCounting ProductCRT

theorem score_lower (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 3333000000 ≤ L)
    {K : ℝ} (hK : (51/50 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (193/1000 : ℝ) ≤ richertScore M c r L (Real.log 20000) K/((L : ℝ)*goldbachDensity M primes.toFinset) := by
  have hd := core_denominator_pos M L (by omega)
  have hcp : ∀ p ∈ primes.toFinset, c.Coprime p := by
    rcases hc with rfl | rfl
    · exact fun p _ => Nat.coprime_one_left p
    · exact wheel_coprime_two
  have hcount := (le_div_iff₀ hd).mp
    (normalized_core_survivor_lower M c 6 r L (by omega) hcp wheel_coprime_six hw)
  have hp := numerical_two_component_penalty M c r L hc hL hw ha hb hcop
  have hn : (0 : ℝ) ≤ ∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
      (richert (Real.log 20000) (6*t+r)+richert (Real.log 20000) (M-c*(6*t+r))) :=
    Finset.sum_nonneg (fun t _ => add_nonneg (richert_nonneg _ _) (richert_nonneg _ _))
  have hk := div_le_div_of_nonneg_left hn (by norm_num : (0 : ℝ) < 51/50) hK
  apply (le_div_iff₀ hd).mpr
  rw [richertScore_eq]
  nlinarith


theorem actual_product_penalty_normalized (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 100000000000)
    (hc : c=1 ∨ c=2) (hL : 3333000000 ≤ L)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r)) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N c 6 r),
      productSquarePenalty (deletionPrimeWindow N primes.toFinset) (6*t+r) (N-c*(6*t+r)))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (1863/10000 : ℝ) := by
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
  exact (div_le_div_of_nonneg_right h (core_denominator_pos N L (by omega)).le).trans
    (phase_product_budget_normalized N c r L hN hupper hL (fun _ => 1) (fun _ => 1))

theorem deleted_score_lower (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 100000000000)
    (hc : c=1 ∨ c=2) (hL : 3333000000 ≤ L)
    {K : ℝ} (hK : (51/50 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (3/500 : ℝ) ≤ deletedRichertScore N c r L (Real.log 20000) K/
      ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  rw [deletedRichertScore,sub_div]
  have hs := score_lower N c r L hc (by omega) hK hw ha hb hcop
  have hp := actual_product_penalty_normalized N c r L hN hupper hc hL hw ha hb
  linarith

end HundredBillion
end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
