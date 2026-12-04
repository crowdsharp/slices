import Goldbach.Rung9CoreCount
import Goldbach.CutoffDeletionBounds

/-! A small fixed Selberg level suffices for the tenth-stage Richert deletions. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung9
namespace Budget
open ArithmeticSupports SelbergCounting LogGridDP LogDP

theorem level200_mass : levelRootMass primes.toFinset 200=89 := by decide +kernel

theorem level200_normalizedJ_exact :
    normalizedJ primes.toFinset 200=(43684098761007/62298863484143 : ℝ) := by
  have h : rationalNormalizedJ primes.toFinset 200=(43684098761007/62298863484143 : ℚ) := by
    decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem level200_normalizedJ_lower : (7/10 : ℝ)≤normalizedJ primes.toFinset 200 := by
  rw [level200_normalizedJ_exact]
  norm_num

theorem level200_error (M L : ℕ) (hL : 2635231381≤L) :
    (goldbachUpsilon M primes.toFinset 200)^2/((L : ℝ)*goldbachDensity M primes.toFinset)≤
      (19/1000000 : ℝ) := by
  have h := cutoff_deletion_error_uniform M L 200 2635231381 89 primes_valid
    (by norm_num) hL (by norm_num) (by norm_num : (0 : ℝ)<3444525/21553277)
    (density_lower M) (by rw [level200_mass])
  exact h.trans (by norm_num)

theorem level200_cost (M L q k : ℕ) (hL : 2635231381≤L) (hq : 0<q) :
    cappedPrimePowerBound M primes.toFinset L q k 200/((L : ℝ)*goldbachDensity M primes.toFinset)≤
      (10/7 : ℝ)/(q^k : ℕ)+19/1000000 := by
  have h := capped_selberg_normalized M L q k primes_valid (by omega) hq
    (by norm_num : (1 : ℝ)≤200) (by norm_num : (0 : ℝ)<7/10)
    level200_normalizedJ_lower (level200_error M L hL)
  convert h using 1
  ring

theorem level200_richert_budget_normalized (M L : ℕ) (hL : 2635231381≤L) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, 0<q) (A : ℝ) :
    cappedRichertBudget M primes.toFinset Q L A (fun _=>200)/((L : ℝ)*goldbachDensity M primes.toFinset)≤
      (10/7 : ℝ)*(∑ q∈Q, richertWeight A q/(q : ℝ))+
        (19/1000000 : ℝ)*(∑ q∈Q, richertWeight A q) := by
  rw [cappedRichertBudget,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have h := mul_le_mul_of_nonneg_left (level200_cost M L q 1 hL (hQ q hq)) (richertWeight_nonneg A q)
  simp only [pow_one] at h
  convert h using 1 <;> ring

end Budget
end Rung9
end SourcePower
end Goldbach
