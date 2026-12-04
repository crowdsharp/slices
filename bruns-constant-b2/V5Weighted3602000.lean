import V5Weighted3602000Prefix
import V5Tail3602000
import BrunTitchmarsh.EulerGamma47
import BrunTitchmarsh.Table4Enclosures47

namespace JacobsthalFormal.V5Transfer
open BrunTitchmarsh
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
attribute [local irreducible] primePowerCorrection

theorem weighted_tail_3602000_lower :
    (22226/10^11:ℝ)<weightedPrimeCorrectionTail 3602000 := by
  have h := prime_log_tail_theta_lower47 (by norm_num : (36288:ℝ)≤3602000)
  have ht := Extension.theta_3602000_sharp
  norm_num at h
  linarith

theorem weighted_constant_3602000_strong :
    -(1332582485390/10^12:ℝ)<mertensWeightedConstant ∧
      mertensWeightedConstant< -(1332582220364/10^12:ℝ) := by
  have hg := euler_gamma_bounds47
  have hp := Extension.weighted_prefix_3602000
  have hl := weighted_tail_3602000_lower
  have hu := Tail3602000.weighted_tail_upper
  unfold weightedPrimeCorrectionTail at hl hu
  norm_num only [Nat.floor_ofNat] at hl hu
  unfold mertensWeightedConstant
  constructor <;> linarith only [hg.1,hg.2,hp.1,hp.2,hl,hu]

theorem selbergEta_one_3602000 :
    (1332582220364/10^12:ℝ)<selbergEta 1 ∧ selbergEta 1<(1332582485390/10^12:ℝ) := by
  have he : selbergEta 1 = -mertensWeightedConstant := by
    simp only [selbergEta,Nat.primeFactors_one,Finset.sum_empty,add_zero,
      mertensWeightedConstant,mertensWeightedCorrection_tsum_primes47]
    ring
  rw [he]
  have h := weighted_constant_3602000_strong
  constructor <;> linarith only [h.1,h.2]
end
end JacobsthalFormal.V5Transfer
