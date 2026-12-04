import Goldbach.Cutoff20kCosts

/-! Reuse the finite square certificate and cover the enlarged tail by integers. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
open ArithmeticSupports SelbergCounting

def squareTail : Finset ℕ := Finset.Ico 20000 200000
def squareCover : Finset ℕ := squareSet ∪ squareTail
def squareEnvelope (p : ℕ) : ℝ := if p < 20000 then mixedSquareCost p else
  2*(5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/66660000)

theorem square_cost_normalized (N L q : ℕ) (hL : 66660000 ≤ L) (hq : 0 < q) (W : ℝ) :
    2*cappedPrimePowerBound N primes.toFinset L q 2 W/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ squareEnvelope q := by
  by_cases hsmall : q < 20000
  · rw [squareEnvelope,if_pos hsmall]
    have h := mul_le_mul_of_nonneg_left (EightHundredMillion.combined_cost N L q 2 (by omega) hq W)
      (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    ring
  · rw [squareEnvelope,if_neg hsmall]
    have h := mul_le_mul_of_nonneg_left (bare_cost N L q 2 hL hq W) (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1 <;> ring

theorem square_window_subset {N : ℕ} (hN : N ≤ 40000000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareCover := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  by_cases hsmall : q < 20000
  · exact Finset.mem_union_left _ (mem_squareSet.mpr ⟨deletion_prime_ge_twentynine hd,hsmall,hp⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_Ico.mpr
    have hle : q ≤ 200000 := by nlinarith
    have hne : q ≠ 200000 := by intro he; subst q; norm_num at hp
    omega

theorem tail_cost_pointwise {p : ℕ} (hp : p ∈ squareTail) :
    squareEnvelope p ≤ 2*(5681/1215 : ℝ)*(1/400000000+1/66660000) := by
  have hlo := (Finset.mem_Ico.mp hp).1
  have hs : (400000000 : ℝ) ≤ ((p^2 : ℕ) : ℝ) := by
    have h : 400000000 ≤ p^2 := by nlinarith
    exact_mod_cast h
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 400000000) hs
  rw [squareEnvelope,if_neg (by omega)]
  nlinarith

theorem tail_sum_bound : (∑ p ∈ squareTail, squareEnvelope p) ≤ (295/10000 : ℝ) := by
  have h := Finset.sum_le_sum (fun p hp => tail_cost_pointwise hp)
  have hc : squareTail.card = 180000 := by norm_num [squareTail]
  simp only [Finset.sum_const,nsmul_eq_mul,hc] at h
  exact h.trans (by norm_num)

theorem cover_disjoint : Disjoint squareSet squareTail := by
  apply Finset.disjoint_left.mpr
  intro p hp ht
  have hs := (mem_squareSet.mp hp).2.1
  have hl := (Finset.mem_Ico.mp ht).1
  omega

theorem finite_square_sum : (∑ p ∈ squareSet, squareEnvelope p) ≤ (405/10000 : ℝ) := by
  have h : (∑ p ∈ squareSet, squareEnvelope p) = ∑ p ∈ squareSet, mixedSquareCost p := by
    apply Finset.sum_congr rfl
    intro p hp
    exact if_pos (mem_squareSet.mp hp).2.1
  rw [h]
  exact mixed_square_sum

theorem squareEnvelope_nonneg (p : ℕ) : 0 ≤ squareEnvelope p := by
  unfold squareEnvelope
  split_ifs
  · unfold mixedSquareCost
    positivity
  · positivity

theorem mixed_square_cover_sum : (∑ p ∈ squareCover, squareEnvelope p) ≤ (7/100 : ℝ) := by
  rw [squareCover,Finset.sum_union cover_disjoint]
  have hs := finite_square_sum
  have ht := tail_sum_bound
  linarith

end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
