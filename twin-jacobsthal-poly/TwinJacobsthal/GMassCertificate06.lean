import TwinJacobsthal.GMassCertificate05

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_06 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (1536+i)=true →
      0<gMassRootCandidate (1536+i) ∧ (gMassRootCandidate (1536+i))^4≤(1536+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (1536+i) (gMassRootCandidate (1536+i)))≤(1001946/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_1792 : gMassPartialProduct 1792≤(6745113/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=1536) (k:=256)
    (B:=(6732012/1000000:ℚ)) (C:=(1001946/1000000:ℚ)) (D:=(6745113/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_06.1
    (by norm_num; linarith [gMassPartialUpper_1536]) (by norm_num) gMassBlockCertificate_06.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
