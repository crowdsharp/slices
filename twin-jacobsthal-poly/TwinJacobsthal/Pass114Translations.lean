import TwinJacobsthal.Pass114Rows
import TwinJacobsthal.Pass113Translations

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass114
open Goldbach.ArithmeticSupports Pass113
noncomputable section

theorem coprimePairCount_lower_row (i : Fin 5) {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : rowExponent i ≤ s) {ps : List ℕ} (hps : PrimeSupport ps)
    (hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*rowCoefficient i ≤ (coprimePairCount ps a b L:ℝ) := by
  have hv := translationResidues_valid z a b
  have hc := survivor_lower_row i hz hs (translationResidues a b) hv.1 hv.2 L hL
  have hm : (survivorCount z (translationResidues a b) L:ℝ) ≤
      (coprimePairCount ps a b L:ℝ) := by
    exact_mod_cast survivorCount_le_coprimePairCount hps hQ a b L
  exact hc.trans hm

theorem coprimePairCount_lower_log_row (i : Fin 5) {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : rowExponent i ≤ s) {ps : List ℕ} (hps : PrimeSupport ps)
    (hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (2*rowCoefficient i)*(L:ℝ)/(Real.log z)^2 ≤ (coprimePairCount ps a b L:ℝ) := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hl := Real.log_pos (show 1 < z by linarith)
  have hcoef := (row_certificates i).2.2.2.1
  have hm := mul_le_mul_of_nonneg_left (Pass100.lower_both_global hz19).1
    (mul_nonneg (Nat.cast_nonneg L) hcoef.le)
  have hn : 0 ≤ (L:ℝ)*rowCoefficient i := mul_nonneg (Nat.cast_nonneg L) hcoef.le
  apply le_trans _ (coprimePairCount_lower_row i hz hs hps hQ a b L hL)
  apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
  nlinarith only [hm,hn]

theorem coprimePairCount_lower_top {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 2301/100 ≤ s) {ps : List ℕ} (hps : PrimeSupport ps)
    (hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*(12499/12500) ≤ (coprimePairCount ps a b L:ℝ) := by
  have hv := translationResidues_valid z a b
  have hc := survivor_lower_top hz hs (translationResidues a b) hv.1 hv.2 L hL
  have hm : (survivorCount z (translationResidues a b) L:ℝ) ≤
      (coprimePairCount ps a b L:ℝ) := by
    exact_mod_cast survivorCount_le_coprimePairCount hps hQ a b L
  exact hc.trans hm

theorem exists_coprime_pair_961 {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 961/100 ≤ s) {ps : List ℕ} (hps : PrimeSupport ps)
    (hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    ∃ t < L, PairGood ps.prod (a+(t:ℤ)) (b+(t:ℤ)) := by
  have hv := translationResidues_valid z a b
  obtain ⟨t,ht,havoid⟩ := exists_survivor_row 0 hz hs (translationResidues a b) hv.1 hv.2 L hL
  exact ⟨t,ht,survivor_is_coprime_pair hps hQ a b havoid⟩

end
end TwinJacobsthal.Pass114
