import TwinJacobsthal.GMassCertificate01

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_02 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (512+i)=true →
      0<gMassRootCandidate (512+i) ∧ (gMassRootCandidate (512+i))^4≤(512+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (512+i) (gMassRootCandidate (512+i)))≤(1009188/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_768 : gMassPartialProduct 768≤(6658060/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=512) (k:=256)
    (B:=(6597442/1000000:ℚ)) (C:=(1009188/1000000:ℚ)) (D:=(6658060/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_02.1
    (by norm_num; linarith [gMassPartialUpper_512]) (by norm_num) gMassBlockCertificate_02.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
