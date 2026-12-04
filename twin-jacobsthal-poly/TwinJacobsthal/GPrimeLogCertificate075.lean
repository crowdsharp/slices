import TwinJacobsthal.GPrimeLogCertificate074

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_075 :
    gPrimeLogRoundedRun 19200 256 (451277651795,451277676133)=(451279183411,451279208005) := by
  decide +kernel

theorem gPrimeLogBracket_19456 :
    GPrimeLogBracket 19456 (451279183411,451279208005) :=
  gPrimeLogBracket_step (n:=19200) (k:=256)
    (B:=(451277651795,451277676133)) (C:=(451279183411,451279208005))
    gPrimeLogBracket_19200 gPrimeLogRunCertificate_075

end TwinJacobsthal
