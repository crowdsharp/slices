import TwinJacobsthal.GMassCertificate12

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_13 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (3328+i)=true →
      0<gMassRootCandidate (3328+i) ∧ (gMassRootCandidate (3328+i))^4≤(3328+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (3328+i) (gMassRootCandidate (3328+i)))≤(1000590/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_3584 : gMassPartialProduct 3584≤(6786930/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=3328) (k:=256)
    (B:=(6782928/1000000:ℚ)) (C:=(1000590/1000000:ℚ)) (D:=(6786930/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_13.1
    (by norm_num; linarith [gMassPartialUpper_3328]) (by norm_num) gMassBlockCertificate_13.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
