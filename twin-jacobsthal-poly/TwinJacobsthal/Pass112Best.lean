import TwinJacobsthal.Pass112Bounds

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass112
open Goldbach.ArithmeticSupports
noncomputable section

theorem family_length_five (z : ℝ) : explicitLength z (5:ℝ) = Pass111.explicitLengthFive z := by
  unfold explicitLength lengthBudget Pass111.explicitLengthFive Pass111.fiveLengthBudget
  rw [show z^(5:ℝ)=z^(5:ℕ) from Real.rpow_natCast z 5]
  norm_num [mainCoefficient,cubicDenominator]

def bestLength (z : ℝ) : ℕ :=
  min (Pass111.explicitLengthFive z) (min (explicitLength z (9/2)) (explicitLength z (43/10)))

theorem bestLength_le_pass111 (z : ℝ) : bestLength z ≤ Pass111.explicitLengthFive z :=
  min_le_left _ _

theorem bestLength_le_nine_halves (z : ℝ) : bestLength z ≤ explicitLength z (9/2) :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem bestLength_le_fortyThree_tenths (z : ℝ) : bestLength z ≤ explicitLength z (43/10) :=
  (min_le_right _ _).trans (min_le_right _ _)

private theorem pairedBound_min {m L K : ℕ} (hL : PairedBound m L) (hK : PairedBound m K) :
    PairedBound m (min L K) := by
  rcases le_total L K with h | h
  · simpa only [min_eq_left h] using hL
  · simpa only [min_eq_right h] using hK

theorem paired_bound_best {z : ℝ} (hz : 19 ≤ z) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) :
    PairedBound (6*ps.prod) (6*bestLength z) := by
  have h5 := paired_bound_six (k:=5) hz (by norm_num) (by norm_num [cubicDenominator]) hps hs
  have h45 := paired_bound_six (k:=9/2) hz (by norm_num) (by norm_num [cubicDenominator]) hps hs
  have h43 := paired_bound_six (k:=43/10) hz (by norm_num) (by norm_num [cubicDenominator]) hps hs
  rw [family_length_five] at h5
  simpa only [bestLength,mul_min] using pairedBound_min h5 (pairedBound_min h45 h43)

theorem paired_and_twin_best {z : ℝ} (hz : 19 ≤ z) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) :
    pairedJacobsthal (6*ps.prod) ≤ 6*bestLength z ∧
      twinJacobsthal (6*ps.prod) ≤ 6*bestLength z := by
  have hb := paired_bound_best hz hps hs
  have h2 : 2 ∉ ps := by intro h; have := (mem_roughPrimes.mp (hs 2 h)).2.1; omega
  have h3 : 3 ∉ ps := by intro h; have := (mem_roughPrimes.mp (hs 3 h)).2.1; omega
  have hps6 := (hps.cons_prime Nat.prime_three h3).cons_prime Nat.prime_two (by simp [h2])
  have he := pairedJacobsthal_exact hps6.squarefree
  have hprod : (2::3::ps).prod = 6*ps.prod := by simp only [List.prod_cons]; omega
  rw [hprod] at he
  have ht := twin_intervalBound_of_pairedBound hb
  exact ⟨he.2 _ hb,(intervalLength_exact ⟨_,ht⟩).2 _ ht⟩

end
end TwinJacobsthal.Pass112
