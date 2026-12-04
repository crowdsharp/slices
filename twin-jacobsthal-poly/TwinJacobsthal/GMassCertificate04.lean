import TwinJacobsthal.GMassCertificate03

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_04 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (1024+i)=true →
      0<gMassRootCandidate (1024+i) ∧ (gMassRootCandidate (1024+i))^4≤(1024+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (1024+i) (gMassRootCandidate (1024+i)))≤(1003372/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_1280 : gMassPartialProduct 1280≤(6715558/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=1024) (k:=256)
    (B:=(6692989/1000000:ℚ)) (C:=(1003372/1000000:ℚ)) (D:=(6715558/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_04.1
    (by norm_num; linarith [gMassPartialUpper_1024]) (by norm_num) gMassBlockCertificate_04.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
