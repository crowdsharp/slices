import TwinJacobsthal.Pass112Family

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass112
open Goldbach.ArithmeticSupports
noncomputable section

theorem coefficient_nine_halves : mainCoefficient (9/2) = 1379/6275 := by
  norm_num [mainCoefficient,cubicDenominator]

theorem coefficient_fortyThree_tenths : mainCoefficient (43/10) = 157/24637 := by
  norm_num [mainCoefficient,cubicDenominator]

theorem length_nine_halves (z : ℝ) :
    explicitLength z (9/2) = ⌊(6275/5516:ℝ)*(z-2)*(z^(9/2:ℝ)+1)^2*(Real.log z)^4⌋₊+1 := by
  unfold explicitLength lengthBudget
  rw [coefficient_nine_halves]
  norm_num

theorem length_fortyThree_tenths (z : ℝ) :
    explicitLength z (43/10) = ⌊(24637/628:ℝ)*(z-2)*(z^(43/10:ℝ)+1)^2*(Real.log z)^4⌋₊+1 := by
  unfold explicitLength lengthBudget
  rw [coefficient_fortyThree_tenths]
  norm_num

theorem survivor_lower_nine_halves {z : ℝ} (hz : 19 ≤ z) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(1379/6275)-(z-2)*(z^(9/2:ℝ)+1)^2*(1/sieveV z-1) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
  simpa only [coefficient_nine_halves,remainderEnvelope] using
    survivor_lower (k:=9/2) hz (by norm_num) (by norm_num [cubicDenominator]) A hc hcard L

theorem survivor_lower_fortyThree_tenths {z : ℝ} (hz : 19 ≤ z) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(157/24637)-(z-2)*(z^(43/10:ℝ)+1)^2*(1/sieveV z-1) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
  simpa only [coefficient_fortyThree_tenths,remainderEnvelope] using
    survivor_lower (k:=43/10) hz (by norm_num) (by norm_num [cubicDenominator]) A hc hcard L

theorem exists_survivor_nine_halves {z : ℝ} (hz : 19 ≤ z) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) :
    ∃ t < ⌊(6275/5516:ℝ)*(z-2)*(z^(9/2:ℝ)+1)^2*(Real.log z)^4⌋₊+1,
      ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p := by
  simpa only [length_nine_halves] using
    exists_survivor (k:=9/2) hz (by norm_num) (by norm_num [cubicDenominator]) A hc hcard

theorem exists_survivor_fortyThree_tenths {z : ℝ} (hz : 19 ≤ z) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) :
    ∃ t < ⌊(24637/628:ℝ)*(z-2)*(z^(43/10:ℝ)+1)^2*(Real.log z)^4⌋₊+1,
      ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p := by
  simpa only [length_fortyThree_tenths] using
    exists_survivor (k:=43/10) hz (by norm_num) (by norm_num [cubicDenominator]) A hc hcard

end
end TwinJacobsthal.Pass112
