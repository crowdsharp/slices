import TwinJacobsthal.GMassCertificate11

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_12 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (3072+i)=true →
      0<gMassRootCandidate (3072+i) ∧ (gMassRootCandidate (3072+i))^4≤(3072+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (3072+i) (gMassRootCandidate (3072+i)))≤(1000566/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_3328 : gMassPartialProduct 3328≤(6782928/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=3072) (k:=256)
    (B:=(6779091/1000000:ℚ)) (C:=(1000566/1000000:ℚ)) (D:=(6782928/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_12.1
    (by norm_num; linarith [gMassPartialUpper_3072]) (by norm_num) gMassBlockCertificate_12.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
