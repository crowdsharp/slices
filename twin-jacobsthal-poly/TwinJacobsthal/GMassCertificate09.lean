import TwinJacobsthal.GMassCertificate08

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gMassBlockCertificate_09 :
    (∀ i ∈ Finset.range 256,qLeadingPrimeCheck (2304+i)=true →
      0<gMassRootCandidate (2304+i) ∧ (gMassRootCandidate (2304+i))^4≤(2304+i)^3*100^4) ∧
    (∏ i ∈ Finset.range 256,gMassRationalTerm (2304+i) (gMassRootCandidate (2304+i)))≤(1000990/1000000:ℚ) := by
  decide +kernel

theorem gMassPartialUpper_2560 : gMassPartialProduct 2560≤(6768696/1000000:ℝ) := by
  have h := gMassPartialProduct_step_upper (N:=2304) (k:=256)
    (B:=(6762001/1000000:ℚ)) (C:=(1000990/1000000:ℚ)) (D:=(6768696/1000000:ℚ))
    gMassRootCandidate gMassBlockCertificate_09.1
    (by norm_num; linarith [gMassPartialUpper_2304]) (by norm_num) gMassBlockCertificate_09.2 (by norm_num)
  norm_num at h ⊢ <;> linarith

end TwinJacobsthal
