import TwinJacobsthal.GMassCertificate10

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_11 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (2816+i)=true →
      0<gMassRootCandidate (2816+i) ∧ (gMassRootCandidate (2816+i))^4≤(2816+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (2816+i) (gMassRootCandidate (2816+i)))≤(1000669/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_3072 : gMassPartialProduct 3072≤(6779091/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=2816) (k:=256)
    (B:=(6774558/1000000:ℚ)) (C:=(1000669/1000000:ℚ)) (D:=(6779091/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_11.1
    (by norm_num; linarith [gMassPartialUpper_2816]) (by norm_num) gMassBlockCertificate_11.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
