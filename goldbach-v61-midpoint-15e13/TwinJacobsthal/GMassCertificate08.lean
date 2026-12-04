import TwinJacobsthal.GMassCertificate07

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_08 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (2048+i)=true →
      0<gMassRootCandidate (2048+i) ∧ (gMassRootCandidate (2048+i))^4≤(2048+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (2048+i) (gMassRootCandidate (2048+i)))≤(1001173/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_2304 : gMassPartialProduct 2304≤(6762001/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=2048) (k:=256)
    (B:=(6754078/1000000:ℚ)) (C:=(1001173/1000000:ℚ)) (D:=(6762001/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_08.1
    (by norm_num; linarith [gMassPartialUpper_2048]) (by norm_num) gMassBlockCertificate_08.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
