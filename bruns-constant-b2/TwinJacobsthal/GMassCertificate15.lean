import TwinJacobsthal.GMassCertificate14

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_15 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (3840+i)=true →
      0<gMassRootCandidate (3840+i) ∧ (gMassRootCandidate (3840+i))^4≤(3840+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (3840+i) (gMassRootCandidate (3840+i)))≤(1000451/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_4096 : gMassPartialProduct 4096≤(6793170/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=3840) (k:=256)
    (B:=(6790107/1000000:ℚ)) (C:=(1000451/1000000:ℚ)) (D:=(6793170/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_15.1
    (by norm_num; linarith [gMassPartialUpper_3840]) (by norm_num) gMassBlockCertificate_15.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
