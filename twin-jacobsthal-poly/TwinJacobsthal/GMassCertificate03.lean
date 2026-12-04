import TwinJacobsthal.GMassCertificate02

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_03 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (768+i)=true →
      0<gMassRootCandidate (768+i) ∧ (gMassRootCandidate (768+i))^4≤(768+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (768+i) (gMassRootCandidate (768+i)))≤(1005246/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_1024 : gMassPartialProduct 1024≤(6692989/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=768) (k:=256)
    (B:=(6658060/1000000:ℚ)) (C:=(1005246/1000000:ℚ)) (D:=(6692989/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_03.1
    (by norm_num; linarith [gMassPartialUpper_768]) (by norm_num) gMassBlockCertificate_03.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
