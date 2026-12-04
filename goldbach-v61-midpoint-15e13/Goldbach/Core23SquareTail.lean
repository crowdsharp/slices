import Goldbach.Core23SquareData

/-! Cover square factors beyond the prime table by all integers in a short
interval. This intentionally includes composites, keeping the bound unconditional. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
open ArithmeticSupports SelbergCounting

def squareTail : Finset ℕ := Finset.Ico 20000 29000
def squareCover : Finset ℕ := squareSet ∪ squareTail

theorem square_window_subset {N : ℕ} (hN : N ≤ 800000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareCover := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  by_cases hsmall : q < 20000
  · exact Finset.mem_union_left _ (mem_squareSet.mpr ⟨deletion_prime_ge_twentynine hd,hsmall,hp⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_Ico.mpr
    refine ⟨by omega,?_⟩
    nlinarith

theorem tail_cost_pointwise {p : ℕ} (hp : p ∈ squareTail) :
    mixedSquareCost p ≤ 2*(5681/1215 : ℝ)*(1/400000000+1/33330000) := by
  have hlo := (Finset.mem_Ico.mp hp).1
  have hs : (400000000 : ℝ) ≤ ((p^2 : ℕ) : ℝ) := by
    have h : 400000000 ≤ p^2 := by nlinarith
    exact_mod_cast h
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 400000000) hs
  have hm := min_le_right (1/((p^2 : ℕ) : ℝ)+(17043/55550000 : ℝ))
    ((5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/33330000))
  unfold mixedSquareCost
  nlinarith

theorem tail_sum_bound : (∑ p ∈ squareTail, mixedSquareCost p) ≤ (28/10000 : ℝ) := by
  have h := Finset.sum_le_sum (fun p hp => tail_cost_pointwise hp)
  have hc : squareTail.card = 9000 := by norm_num [squareTail]
  simp only [Finset.sum_const,nsmul_eq_mul,hc] at h
  exact h.trans (by norm_num)

theorem cover_disjoint : Disjoint squareSet squareTail := by
  apply Finset.disjoint_left.mpr
  intro p hp ht
  have hsmall := (mem_squareSet.mp hp).2.1
  have hlarge := (Finset.mem_Ico.mp ht).1
  omega

theorem mixed_square_cover_sum : (∑ p ∈ squareCover, mixedSquareCost p) ≤ (433/10000 : ℝ) := by
  rw [squareCover,Finset.sum_union cover_disjoint]
  have hs := mixed_square_sum
  have ht := tail_sum_bound
  linarith

end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
