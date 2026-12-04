import TwinJacobsthal.Pass168Stirling
import Mathlib.Data.Rat.BigOperators

namespace TwinJacobsthal.Pass168
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000

noncomputable def stirlingTermQ (upper : Bool) (d : ℕ) : ℚ :=
  let c := -mobCoeff d/(d:ℚ)
  let k := logDyadicExponentPrecise d
  c*(if upper == decide (0 ≤ c) then rationalLogUpperPrecise d k 32
      else rationalLogLowerPrecise d k 32)

private theorem stirling_term_enclosure {d : ℕ} (hd : 0 < d) :
    (stirlingTermQ false d:ℝ) ≤ -((mobCoeff d:ℝ)/d)*Real.log d ∧
      -((mobCoeff d:ℝ)/d)*Real.log d ≤ (stirlingTermQ true d:ℝ) := by
  let c : ℚ := -mobCoeff d/(d:ℚ)
  have hC : (c:ℝ) = -((mobCoeff d:ℝ)/d) := by
    unfold c
    push_cast
    ring
  have hlo := rationalLogLowerPrecise_le_log (m:=32) hd (le_pow_logDyadicExponentPrecise d)
  have hhi := log_le_rationalLogUpperPrecise (m:=32) hd (le_pow_logDyadicExponentPrecise d)
  rw [← hC]
  by_cases hc : 0 ≤ c
  · have h : 0 ≤ (c:ℝ) := by exact_mod_cast hc
    constructor
    · simpa [stirlingTermQ,show -mobCoeff d/(d:ℚ)=c by rfl,hc] using mul_le_mul_of_nonneg_left hlo h
    · simpa [stirlingTermQ,show -mobCoeff d/(d:ℚ)=c by rfl,hc] using mul_le_mul_of_nonneg_left hhi h
  · have h : (c:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    constructor
    · simpa [stirlingTermQ,show -mobCoeff d/(d:ℚ)=c by rfl,hc] using mul_le_mul_of_nonpos_left hhi h
    · simpa [stirlingTermQ,show -mobCoeff d/(d:ℚ)=c by rfl,hc] using mul_le_mul_of_nonpos_left hlo h

private theorem stirling_arithmetic :
    (10000872/10^7:ℚ) ≤ ∑ d ∈ Finset.Icc 1 155, stirlingTermQ false d ∧
      (∑ d ∈ Finset.Icc 1 155, stirlingTermQ true d) ≤ (10000875/10^7:ℚ) := by
  decide +kernel

theorem stirling_constant_enclosure :
    (10000872/10^7:ℝ) ≤ stirlingConstant ∧ stirlingConstant ≤ (10000875/10^7:ℝ) := by
  have hL : (10000872/10^7:ℝ) ≤ ((∑ d ∈ Finset.Icc 1 155, stirlingTermQ false d : ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr stirling_arithmetic.1
  have hU : ((∑ d ∈ Finset.Icc 1 155, stirlingTermQ true d : ℚ):ℝ) ≤ (10000875/10^7:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr stirling_arithmetic.2
  rw [Rat.cast_sum] at hL hU
  exact ⟨hL.trans (Finset.sum_le_sum (fun _ hd => (stirling_term_enclosure (Finset.mem_Icc.mp hd).1).1)),
    (Finset.sum_le_sum (fun _ hd => (stirling_term_enclosure (Finset.mem_Icc.mp hd).1).2)).trans hU⟩

end
end TwinJacobsthal.Pass168
