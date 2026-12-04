import TwinJacobsthal.Pass115Jacobsthal
import TwinJacobsthal.Pass115Power
import TwinJacobsthal.Pass112Bounds

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass115
open Goldbach.ArithmeticSupports Pass112
noncomputable section

theorem paired_and_twin_power {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 6496/225 < cubicDenominator k) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, 5 ≤ p ∧ (p:ℝ) < z) :
    pairedJacobsthal (6*ps.prod) ≤ 6*seededPowerLength z k ∧
      twinJacobsthal (6*ps.prod) ≤ 6*seededPowerLength z k := by
  have hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊ := by
    intro p hp
    exact mem_roughPrimes.mpr ⟨Nat.lt_ceil.mpr (hs p hp).2,(hs p hp).1,hps.2 p hp⟩
  have hL := Nat.mul_le_mul_left 6 (seededLength_le_seededPowerLength hz hk hd)
  exact ⟨(pairedJacobsthal_seeded_six hz hk hd hps hQ).trans hL,
    (twinJacobsthal_seeded_six hz hk hd hps hQ).trans hL⟩

theorem powerLength_418 (z : ℝ) :
    seededPowerLength z (209/50) =
      ⌊(24599611/119611:ℝ)*z^(234/25:ℝ)*(Real.log z)^4⌋₊+1 := by
  norm_num [seededPowerLength,seededPowerBudget,seededCoefficient,cubicDenominator]

theorem powerLength_43 (z : ℝ) :
    seededPowerLength z (43/10) =
      ⌊(229733/33893:ℝ)*z^(48/5:ℝ)*(Real.log z)^4⌋₊+1 := by
  norm_num [seededPowerLength,seededPowerBudget,seededCoefficient,cubicDenominator]

/-- The smaller exponent 234/25 holds for all z >= 19. -/
theorem paired_and_twin_418 {z : ℝ} (hz : 19 ≤ z) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, 5 ≤ p ∧ (p:ℝ) < z) :
    pairedJacobsthal (6*ps.prod) ≤
        6*(⌊(24599611/119611:ℝ)*z^(234/25:ℝ)*(Real.log z)^4⌋₊+1) ∧
      twinJacobsthal (6*ps.prod) ≤
        6*(⌊(24599611/119611:ℝ)*z^(234/25:ℝ)*(Real.log z)^4⌋₊+1) := by
  simpa only [powerLength_418] using paired_and_twin_power (k:=209/50) hz
    (by norm_num) (by norm_num [cubicDenominator]) hps hs

/-- A much smaller coefficient at the previous exponent 48/5. -/
theorem paired_and_twin_43 {z : ℝ} (hz : 19 ≤ z) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, 5 ≤ p ∧ (p:ℝ) < z) :
    pairedJacobsthal (6*ps.prod) ≤
        6*(⌊(229733/33893:ℝ)*z^(48/5:ℝ)*(Real.log z)^4⌋₊+1) ∧
      twinJacobsthal (6*ps.prod) ≤
        6*(⌊(229733/33893:ℝ)*z^(48/5:ℝ)*(Real.log z)^4⌋₊+1) := by
  simpa only [powerLength_43] using paired_and_twin_power (k:=43/10) hz
    (by norm_num) (by norm_num [cubicDenominator]) hps hs

theorem cutoff_product_bounds {z : ℝ} (hz : 19 ≤ z) :
    pairedJacobsthal (6*∏ p ∈ roughPrimes ⌈z⌉₊, p) ≤
        6*(⌊(24599611/119611:ℝ)*z^(234/25:ℝ)*(Real.log z)^4⌋₊+1) ∧
      twinJacobsthal (6*∏ p ∈ roughPrimes ⌈z⌉₊, p) ≤
        6*(⌊(24599611/119611:ℝ)*z^(234/25:ℝ)*(Real.log z)^4⌋₊+1) := by
  have hs : ∀ p ∈ (roughPrimes ⌈z⌉₊).toList, 5 ≤ p ∧ (p:ℝ) < z := by
    intro p hp
    have h := mem_roughPrimes.mp (Finset.mem_toList.mp hp)
    exact ⟨h.2.1,Nat.lt_ceil.mp h.1⟩
  simpa only [Finset.prod_toList] using paired_and_twin_418 hz (roughPrimeSupport z) hs

end
end TwinJacobsthal.Pass115
