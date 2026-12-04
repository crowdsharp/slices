import TwinJacobsthal.GMassCertificate09

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_10 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (2560+i)=true →
      0<gMassRootCandidate (2560+i) ∧ (gMassRootCandidate (2560+i))^4≤(2560+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (2560+i) (gMassRootCandidate (2560+i)))≤(1000866/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_2816 : gMassPartialProduct 2816≤(6774558/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=2560) (k:=256)
    (B:=(6768696/1000000:ℚ)) (C:=(1000866/1000000:ℚ)) (D:=(6774558/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_10.1
    (by norm_num; linarith [gMassPartialUpper_2560]) (by norm_num) gMassBlockCertificate_10.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
