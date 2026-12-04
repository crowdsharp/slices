import Goldbach.HundredBSquareData

set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
namespace HundredBillion
open ArithmeticSupports SelbergCounting

/-! Finite small-prime costs and a prime tail controlled by reciprocal-square
summation. Only the rounding-error term uses the crude interval cardinality. -/
def squareTail : Finset ℕ := (Finset.Ico 1000 316228).filter Nat.Prime
def squareCover : Finset ℕ := squareSet ∪ squareTail
def squareEnvelope (p : ℕ) : ℝ := if p < 1000 then mixedSquareCost p else
  2*(5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/3333000000)

theorem square_cost_normalized (N L q : ℕ) (hL : 3333000000 ≤ L) (hq : 0 < q) (W : ℝ) :
    2*cappedPrimePowerBound N primes.toFinset L q 2 W/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ squareEnvelope q := by
  by_cases hsmall : q < 1000
  · rw [squareEnvelope,if_pos hsmall]
    have h := mul_le_mul_of_nonneg_left (linear_cost N L q 2 hL hq W)
      (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    ring
  · rw [squareEnvelope,if_neg hsmall]
    have h := mul_le_mul_of_nonneg_left (bare_cost N L q 2 hL hq W) (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1 <;> ring

theorem square_window_subset {N : ℕ} (hN : N ≤ 100000000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareCover := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  by_cases hsmall : q < 1000
  · exact Finset.mem_union_left _ (mem_squareSet.mpr ⟨deletion_prime_ge_twentynine hd,hsmall,hp⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega,?_⟩,hp⟩
    nlinarith

theorem tail_card_le : squareTail.card ≤ 315228 := by
  have h := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Ico 1000 316228))
  norm_num only [Nat.card_Ico] at h
  exact h

/-- Reusable tail estimate: reciprocal-square mass uses prime spacing,
while only the additive rounding error depends on the number of terms. -/
theorem prime_tail_bare_sum_bound (Q : Finset ℕ) (z L : ℕ) (hz : 3 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, 2*(5681/1215 : ℝ)*(1/((q^2 : ℕ) : ℝ)+1/L)) ≤
      2*(5681/1215 : ℝ)*(1/(2*((z : ℝ)-1))+(Q.card : ℝ)/L) := by
  have ht := finite_prime_reciprocal_square_tail Q z hz hQ hQz
  have he : (∑ q ∈ Q, 2*(5681/1215 : ℝ)*(1/((q^2 : ℕ) : ℝ)+1/L)) =
      2*(5681/1215 : ℝ)*((∑ q ∈ Q, 1/(q : ℝ)^2)+(Q.card : ℝ)/L) := by
    simp only [Nat.cast_pow,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add_right ht _) (by norm_num)

theorem tail_sum_bound : (∑ p ∈ squareTail, squareEnvelope p) ≤ (56/10000 : ℝ) := by
  have ht := prime_tail_bare_sum_bound squareTail 1000 3333000000 (by norm_num)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1)
  have hc : (squareTail.card : ℝ) ≤ 315228 := by exact_mod_cast tail_card_le
  have he : (∑ p ∈ squareTail, squareEnvelope p) =
      ∑ p ∈ squareTail, 2*(5681/1215 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/3333000000) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hlo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact if_neg (by omega)
  rw [he]
  norm_num at ht ⊢
  linarith

theorem cover_disjoint : Disjoint squareSet squareTail := by
  apply Finset.disjoint_left.mpr
  intro p hp ht
  have hs := (mem_squareSet.mp hp).2.1
  have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
  omega

theorem finite_square_sum : (∑ p ∈ squareSet, squareEnvelope p) ≤ (176/10000 : ℝ) := by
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

theorem mixed_square_cover_sum : (∑ p ∈ squareCover, squareEnvelope p) ≤ (232/10000 : ℝ) := by
  rw [squareCover,Finset.sum_union cover_disjoint]
  have hs := finite_square_sum
  have ht := tail_sum_bound
  linarith

end HundredBillion
end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
