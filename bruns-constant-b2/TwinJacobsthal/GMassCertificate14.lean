import TwinJacobsthal.GMassCertificate13

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_14 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (3584+i)=true →
      0<gMassRootCandidate (3584+i) ∧ (gMassRootCandidate (3584+i))^4≤(3584+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (3584+i) (gMassRootCandidate (3584+i)))≤(1000468/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_3840 : gMassPartialProduct 3840≤(6790107/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=3584) (k:=256)
    (B:=(6786930/1000000:ℚ)) (C:=(1000468/1000000:ℚ)) (D:=(6790107/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_14.1
    (by norm_num; linarith [gMassPartialUpper_3584]) (by norm_num) gMassBlockCertificate_14.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
