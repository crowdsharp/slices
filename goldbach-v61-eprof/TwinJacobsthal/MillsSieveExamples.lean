import TwinJacobsthal.MillsSieveTransfer
import TwinJacobsthal.RoughPairCollisions

namespace TwinJacobsthal
noncomputable section

/-- Integral endpoints are open: (9,15) has five starts and three starts
whose translate by 2 remains inside. -/
theorem mills_integral_open_window :
    millsIntervalFirst 2 3 = 10 ∧ millsIntervalStop 2 3 = 15 ∧
      millsStartingLength 2 3 = 5 ∧ millsPairLength 2 1 3 = 3 := by
  norm_num [millsIntervalFirst, millsIntervalStop, millsStartingLength, millsPairLength,
    Real.rpow_two]

/-- A shift longer than the open interval gives zero candidate indices. -/
theorem mills_empty_shifted_window : millsPairLength 2 3 3 = 0 := by
  norm_num [millsPairLength, millsIntervalFirst, millsIntervalStop, Real.rpow_two]

/-- The floor/ceiling formula also handles nonintegral endpoints exactly. -/
theorem mills_nonintegral_window :
    millsIntervalFirst 2 (7 / 2) = 13 ∧ millsIntervalStop 2 (7 / 2) = 20 ∧
      millsPairLength 2 1 (7 / 2) = 5 := by
  have hf : ⌊(49 / 4 : ℝ)⌋₊ = 12 :=
    (Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 49 / 4)).mpr (by norm_num)
  have hc : ⌈(77 / 4 : ℝ)⌉₊ = 20 := by
    have hle : ⌈(77 / 4 : ℝ)⌉₊ ≤ 20 := Nat.ceil_le.mpr (by norm_num)
    have hlt : 19 < ⌈(77 / 4 : ℝ)⌉₊ := Nat.lt_ceil.mpr (by norm_num)
    omega
  norm_num [millsIntervalFirst, millsIntervalStop, millsPairLength, Real.rpow_two]
  norm_num [hf, hc]

/-- For shift 6 there is one forbidden class at 2 and 3, and two at 5. -/
theorem rough_pair_shift_six_local_classes :
    roughPairResidues 17 3 2 = {1} ∧ roughPairResidues 17 3 3 = {1} ∧
      roughPairResidues 17 3 5 = {2, 3} := by
  decide +kernel

end
end TwinJacobsthal
