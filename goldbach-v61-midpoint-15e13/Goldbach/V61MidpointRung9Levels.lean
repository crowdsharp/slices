import Goldbach.Rung9CoreCount
import Goldbach.CutoffDeletionBounds
import Goldbach.RationalNormalizedJ

/-! Exact Selberg cutoffs for the two longer Rung 9 centered intervals. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
open scoped BigOperators
noncomputable section

namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting LogGridDP LogDP

/-- Sum the capped Selberg estimate after retaining the actual level's
normalized main term and square remainder. -/
theorem normalized_richert_budget_of_level (N L W : ℕ) {P Q : Finset ℕ} {A J E : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hL : 0 < L) (hQ : ∀ q ∈ Q, 0 < q)
    (hW : 1 ≤ W) (hJ : 0 < J) (hJlo : J ≤ normalizedJ P W)
    (hE : (goldbachUpsilon N P W)^2 / ((L : ℝ)*goldbachDensity N P) ≤ E) :
    cappedRichertBudget N P Q L A (fun _ => W) / ((L : ℝ)*goldbachDensity N P) ≤
      (1/J)*(∑ q ∈ Q, richertWeight A q/(q : ℝ)) + E*(∑ q ∈ Q, richertWeight A q) := by
  rw [cappedRichertBudget, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have ht := capped_selberg_normalized N L q 1 hP hL (hQ q hq) (by exact_mod_cast hW) hJ hJlo hE
  simp only [pow_one] at ht
  have h := mul_le_mul_of_nonneg_left ht (richertWeight_nonneg A q)
  convert h using 1 <;> ring

namespace Rung9Extended
open SourcePower.Rung9

theorem level665_mass : levelRootMass primes.toFinset 665 = 241 := by decide +kernel

theorem level805_mass : levelRootMass primes.toFinset 805 = 281 := by decide +kernel

theorem level665_j_lower : (809/1000 : ℝ) ≤ normalizedJ primes.toFinset 665 := by
  have h : (809/1000 : ℚ) ≤ rationalNormalizedJ primes.toFinset 665 := by decide +kernel
  change _ ≤ normalizedJ primes.toFinset ((665 : ℕ) : ℝ)
  rw [← rationalNormalizedJ_cast primes.toFinset 665]
  have hc : ((809/1000 : ℚ) : ℝ) ≤ (rationalNormalizedJ primes.toFinset 665 : ℝ) := Rat.cast_le.mpr h
  norm_num at hc
  exact hc

theorem level805_j_lower : (8239/10000 : ℝ) ≤ normalizedJ primes.toFinset 805 := by
  have h : (8239/10000 : ℚ) ≤ rationalNormalizedJ primes.toFinset 805 := by decide +kernel
  change _ ≤ normalizedJ primes.toFinset ((805 : ℕ) : ℝ)
  rw [← rationalNormalizedJ_cast primes.toFinset 805]
  have hc : ((8239/10000 : ℚ) : ℝ) ≤ (rationalNormalizedJ primes.toFinset 805 : ℝ) := Rat.cast_le.mpr h
  norm_num at hc
  exact hc

theorem level665_error (N L : ℕ) (hL : 34500000000 ≤ L) :
    (goldbachUpsilon N primes.toFinset 665)^2 / ((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (106/10000000 : ℝ) := by
  have h := cutoff_deletion_error_uniform N L 665 34500000000 241 primes_valid
    (by norm_num) hL (by norm_num) (by norm_num : (0 : ℝ)<3444525/21553277)
    (density_lower N) (by rw [level665_mass])
  exact h.trans (by norm_num)

theorem level805_error (N L : ℕ) (hL : 42400000000 ≤ L) :
    (goldbachUpsilon N primes.toFinset 805)^2 / ((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (117/10000000 : ℝ) := by
  have h := cutoff_deletion_error_uniform N L 805 42400000000 281 primes_valid
    (by norm_num) hL (by norm_num) (by norm_num : (0 : ℝ)<3444525/21553277)
    (density_lower N) (by rw [level805_mass])
  exact h.trans (by norm_num)

end Rung9Extended
end Goldbach.MidpointSift
