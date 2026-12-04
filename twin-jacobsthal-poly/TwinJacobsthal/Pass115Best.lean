import TwinJacobsthal.Pass115Bounds
import TwinJacobsthal.Pass112Best

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass115
open Goldbach.ArithmeticSupports
noncomputable section

def bestLength (z : ℝ) : ℕ :=
  min (Pass112.bestLength z) (min (seededLength z (209/50)) (seededLength z (43/10)))

theorem bestLength_le_previous (z : ℝ) : bestLength z ≤ Pass112.bestLength z :=
  min_le_left _ _

theorem bestLength_le_418 (z : ℝ) : bestLength z ≤ seededLength z (209/50) :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem bestLength_le_43 (z : ℝ) : bestLength z ≤ seededLength z (43/10) :=
  (min_le_right _ _).trans (min_le_right _ _)

private theorem pairedBound_min {m L K : ℕ} (hL : PairedBound m L) (hK : PairedBound m K) :
    PairedBound m (min L K) := by
  rcases le_total L K with h | h
  · simpa only [min_eq_left h] using hL
  · simpa only [min_eq_right h] using hK

theorem paired_bound_best {z : ℝ} (hz : 19 ≤ z) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) :
    PairedBound (6*ps.prod) (6*bestLength z) := by
  have hold := Pass112.paired_bound_best hz hps hs
  have h418 := paired_bound_seeded_six (k:=209/50) hz (by norm_num)
    (by norm_num [Pass112.cubicDenominator]) hps hs
  have h43 := paired_bound_seeded_six (k:=43/10) hz (by norm_num)
    (by norm_num [Pass112.cubicDenominator]) hps hs
  simpa only [bestLength,mul_min] using pairedBound_min hold (pairedBound_min h418 h43)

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
end TwinJacobsthal.Pass115
