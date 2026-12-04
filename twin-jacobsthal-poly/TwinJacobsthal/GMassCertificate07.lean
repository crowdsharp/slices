import TwinJacobsthal.GMassCertificate06

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_07 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (1792+i)=true →
      0<gMassRootCandidate (1792+i) ∧ (gMassRootCandidate (1792+i))^4≤(1792+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (1792+i) (gMassRootCandidate (1792+i)))≤(1001329/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_2048 : gMassPartialProduct 2048≤(6754078/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=1792) (k:=256)
    (B:=(6745113/1000000:ℚ)) (C:=(1001329/1000000:ℚ)) (D:=(6754078/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_07.1
    (by norm_num; linarith [gMassPartialUpper_1792]) (by norm_num) gMassBlockCertificate_07.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
