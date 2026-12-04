import TwinJacobsthal.GPrimeLogCertificate075

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_076 :
    gPrimeLogRoundedRun 19456 256 (451279183411,451279208005)=(451280525739,451280550589) := by
  decide +kernel

theorem gPrimeLogBracket_19712 :
    GPrimeLogBracket 19712 (451280525739,451280550589) :=
  gPrimeLogBracket_step (n:=19456) (k:=256)
    (B:=(451279183411,451279208005)) (C:=(451280525739,451280550589))
    gPrimeLogBracket_19456 gPrimeLogRunCertificate_076

end TwinJacobsthal
