import TwinJacobsthal.GMassCertificate04

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_05 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (1280+i)=true →
      0<gMassRootCandidate (1280+i) ∧ (gMassRootCandidate (1280+i))^4≤(1280+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (1280+i) (gMassRootCandidate (1280+i)))≤(1002450/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_1536 : gMassPartialProduct 1536≤(6732012/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=1280) (k:=256)
    (B:=(6715558/1000000:ℚ)) (C:=(1002450/1000000:ℚ)) (D:=(6732012/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_05.1
    (by norm_num; linarith [gMassPartialUpper_1280]) (by norm_num) gMassBlockCertificate_05.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
