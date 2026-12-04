import TwinJacobsthal.GMassCertificate00

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_01 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (256+i)=true →
      0<gMassRootCandidate (256+i) ∧ (gMassRootCandidate (256+i))^4≤(256+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (256+i) (gMassRootCandidate (256+i)))≤(1024982/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_512 : gMassPartialProduct 512≤(6597442/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=256) (k:=256)
    (B:=(6436641/1000000:ℚ)) (C:=(1024982/1000000:ℚ)) (D:=(6597442/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_01.1
    (by norm_num; linarith [gMassPartialUpper_256]) (by norm_num) gMassBlockCertificate_01.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
