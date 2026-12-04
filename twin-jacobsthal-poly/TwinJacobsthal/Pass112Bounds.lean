import TwinJacobsthal.Pass112Numeric
import TwinJacobsthal.Pass112Jacobsthal
import TwinJacobsthal.Pass112Power

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass112
open Goldbach.ArithmeticSupports
noncomputable section

theorem paired_and_twin_bounds {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 812/25 < cubicDenominator k) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, 5 ≤ p ∧ (p:ℝ) < z) :
    pairedJacobsthal (6*ps.prod) ≤ 6*powerLength z k ∧
      twinJacobsthal (6*ps.prod) ≤ 6*powerLength z k := by
  have hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊ := by
    intro p hp
    exact mem_roughPrimes.mpr ⟨Nat.lt_ceil.mpr (hs p hp).2,(hs p hp).1,hps.2 p hp⟩
  have hL := Nat.mul_le_mul_left 6 (explicitLength_le_powerLength hz hk hd)
  exact ⟨(pairedJacobsthal_bound_six hz hk hd hps hQ).trans hL,
    (twinJacobsthal_bound_six hz hk hd hps hQ).trans hL⟩

theorem powerLength_nine_halves (z : ℝ) :
    powerLength z (9/2) = ⌊(6275/1379:ℝ)*z^10*(Real.log z)^4⌋₊+1 := by
  unfold powerLength powerBudget
  rw [coefficient_nine_halves,show (2*(9/2:ℝ)+1)=(10:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

theorem powerLength_fortyThree_tenths (z : ℝ) :
    powerLength z (43/10) = ⌊(24637/157:ℝ)*z^(48/5:ℝ)*(Real.log z)^4⌋₊+1 := by
  unfold powerLength powerBudget
  rw [coefficient_fortyThree_tenths]
  norm_num

theorem paired_and_twin_nine_halves {z : ℝ} (hz : 19 ≤ z) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, 5 ≤ p ∧ (p:ℝ) < z) :
    pairedJacobsthal (6*ps.prod) ≤ 6*(⌊(6275/1379:ℝ)*z^10*(Real.log z)^4⌋₊+1) ∧
      twinJacobsthal (6*ps.prod) ≤ 6*(⌊(6275/1379:ℝ)*z^10*(Real.log z)^4⌋₊+1) := by
  simpa only [powerLength_nine_halves] using
    paired_and_twin_bounds (k:=9/2) hz (by norm_num) (by norm_num [cubicDenominator]) hps hs

theorem paired_and_twin_fortyThree_tenths {z : ℝ} (hz : 19 ≤ z) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, 5 ≤ p ∧ (p:ℝ) < z) :
    pairedJacobsthal (6*ps.prod) ≤ 6*(⌊(24637/157:ℝ)*z^(48/5:ℝ)*(Real.log z)^4⌋₊+1) ∧
      twinJacobsthal (6*ps.prod) ≤ 6*(⌊(24637/157:ℝ)*z^(48/5:ℝ)*(Real.log z)^4⌋₊+1) := by
  simpa only [powerLength_fortyThree_tenths] using
    paired_and_twin_bounds (k:=43/10) hz (by norm_num) (by norm_num [cubicDenominator]) hps hs

theorem roughPrimeSupport (z : ℝ) : PrimeSupport (roughPrimes ⌈z⌉₊).toList := by
  refine ⟨Finset.nodup_toList _,?_⟩
  intro p hp
  exact (mem_roughPrimes.mp (Finset.mem_toList.mp hp)).2.2

/-- Both Jacobsthal functions have an explicit bound for the modulus
formed by all primes below the real cutoff z. -/
theorem cutoff_product_bounds {z : ℝ} (hz : 19 ≤ z) :
    pairedJacobsthal (6*∏ p ∈ roughPrimes ⌈z⌉₊, p) ≤
        6*(⌊(24637/157:ℝ)*z^(48/5:ℝ)*(Real.log z)^4⌋₊+1) ∧
      twinJacobsthal (6*∏ p ∈ roughPrimes ⌈z⌉₊, p) ≤
        6*(⌊(24637/157:ℝ)*z^(48/5:ℝ)*(Real.log z)^4⌋₊+1) := by
  have hs : ∀ p ∈ (roughPrimes ⌈z⌉₊).toList, 5 ≤ p ∧ (p:ℝ) < z := by
    intro p hp
    have h := mem_roughPrimes.mp (Finset.mem_toList.mp hp)
    exact ⟨h.2.1,Nat.lt_ceil.mp h.1⟩
  simpa only [Finset.prod_toList] using
    paired_and_twin_fortyThree_tenths hz (roughPrimeSupport z) hs

end
end TwinJacobsthal.Pass112
