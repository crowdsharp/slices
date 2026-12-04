import Goldbach.Rung0CommonBudget
import Goldbach.PhaseProductDeletion

/-! Finite square and common-factor budgets on N<=3240000. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

theorem squareSet_card : squareSet.card = 274 := by
  rw [squareSet,List.toFinset_card_of_nodup squarePrimes_nodup,square_count]

theorem square_budget_normalized (N L : ℕ) (hupper : N ≤ 3240000) (hL : 83331 ≤ L)
    (W : ℕ → ℝ) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
      2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (159/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  have hsub : Q ⊆ squareSet := fun q hq => square_window_subset hupper (Finset.mem_filter.mp hq).1
  have hsum : (∑ q ∈ Q, 2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      ∑ q ∈ Q, (14/3 : ℝ)*(1/((q^2 : ℕ) : ℝ)+1/83331) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro q hq
    have hqpos := (mem_squareSet.mp (hsub hq)).2.2.pos
    have h := mul_le_mul_of_nonneg_left (bare_deletion_cost N L q 2 hL hqpos (W q)) (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1 <;> ring
  have hbig : (∑ q ∈ Q, (14/3 : ℝ)*(1/((q^2 : ℕ) : ℝ)+1/83331)) ≤
      ∑ q ∈ squareSet, (14/3 : ℝ)*(1/((q^2 : ℕ) : ℝ)+1/83331) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
  have he : (∑ q ∈ squareSet, (14/3 : ℝ)*(1/((q^2 : ℕ) : ℝ)+1/83331)) =
      (14/3 : ℝ)*((∑ q ∈ squareSet, 1/((q^2 : ℕ) : ℝ))+274/83331) := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    simp [squareSet_card]
    ring
  have h := hsum.trans hbig
  rw [he] at h
  have hr := square_reciprocal_sum
  linarith

theorem localized_product_budget_normalized (N c L : ℕ) (hN : 0 < N) (hupper : N ≤ 3240000)
    (hL : 83331 ≤ L) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c primes.toFinset L Ws Wc/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (259/500 : ℝ) := by
  rw [localizedProductBudget,add_div]
  have hs := square_budget_normalized N L hupper hL Ws
  have hc := common_budget_normalized N c L hN hupper hL Wc
  linarith

theorem phase_product_budget_normalized (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 3240000)
    (hL : 83331 ≤ L) (Ws Wc : ℕ → ℝ) :
    phaseProductBudget N c 6 r primes.toFinset L Ws Wc/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (259/500 : ℝ) :=
  (div_le_div_of_nonneg_right (phaseProductBudget_le_previous N c 6 r L primes.toFinset Ws Wc)
    (core_denominator_pos N L hL).le).trans
      (localized_product_budget_normalized N c L hN hupper hL Ws Wc)

end Rung0
end LogGridDP
end Goldbach
