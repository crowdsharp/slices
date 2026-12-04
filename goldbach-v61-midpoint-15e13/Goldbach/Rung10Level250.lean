import Goldbach.Rung10CoreCount
import Goldbach.CutoffDeletionBounds

/-! A small fixed Selberg level suffices for the eleventh-stage Richert deletions. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung10
namespace Budget
open ArithmeticSupports SelbergCounting LogGridDP LogDP

theorem level250_mass : levelRootMass primes.toFinset 250=123 := by decide +kernel

theorem level250_normalizedJ_exact :
    normalizedJ primes.toFinset 250=(2086652112330465/2928046583754721 : ℝ) := by
  have h : rationalNormalizedJ primes.toFinset 250=(2086652112330465/2928046583754721 : ℚ) := by
    decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem level250_normalizedJ_lower : (89/125 : ℝ)≤normalizedJ primes.toFinset 250 := by
  rw [level250_normalizedJ_exact]
  norm_num

theorem level250_error (M L : ℕ) (hL : 8333333331≤L) :
    (goldbachUpsilon M primes.toFinset 250)^2/((L : ℝ)*goldbachDensity M primes.toFinset)≤
      (3/250000 : ℝ) := by
  have h := cutoff_deletion_error_uniform M L 250 8333333331 123 primes_valid
    (by norm_num) hL (by norm_num) (by norm_num : (0 : ℝ)<155003625/1013004019)
    (density_lower M) (by rw [level250_mass])
  exact h.trans (by norm_num)

theorem level250_cost (M L q k : ℕ) (hL : 8333333331≤L) (hq : 0<q) :
    cappedPrimePowerBound M primes.toFinset L q k 250/((L : ℝ)*goldbachDensity M primes.toFinset)≤
      (125/89 : ℝ)/(q^k : ℕ)+3/250000 := by
  have h := capped_selberg_normalized M L q k primes_valid (by omega) hq
    (by norm_num : (1 : ℝ)≤250) (by norm_num : (0 : ℝ)<89/125)
    level250_normalizedJ_lower (level250_error M L hL)
  convert h using 1
  ring

theorem level250_richert_budget_normalized (M L : ℕ) (hL : 8333333331≤L) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, 0<q) (A : ℝ) :
    cappedRichertBudget M primes.toFinset Q L A (fun _=>250)/((L : ℝ)*goldbachDensity M primes.toFinset)≤
      (125/89 : ℝ)*(∑ q∈Q, richertWeight A q/(q : ℝ))+
        (3/250000 : ℝ)*(∑ q∈Q, richertWeight A q) := by
  rw [cappedRichertBudget,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have h := mul_le_mul_of_nonneg_left (level250_cost M L q 1 hL (hQ q hq)) (richertWeight_nonneg A q)
  simp only [pow_one] at h
  convert h using 1 <;> ring

end Budget
end Rung10
end SourcePower
end Goldbach
