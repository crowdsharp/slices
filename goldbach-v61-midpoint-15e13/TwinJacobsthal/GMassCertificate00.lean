import TwinJacobsthal.GMassRootCandidates

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_00 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (0+i)=true →
      0<gMassRootCandidate (0+i) ∧ (gMassRootCandidate (0+i))^4≤(0+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (0+i) (gMassRootCandidate (0+i)))≤(6436641/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_256 : gMassPartialProduct 256≤(6436641/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=0) (k:=256)
    (B:=(1000000/1000000:ℚ)) (C:=(6436641/1000000:ℚ)) (D:=(6436641/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_00.1
    (by norm_num [gMassPartialProduct]) (by norm_num) gMassBlockCertificate_00.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
