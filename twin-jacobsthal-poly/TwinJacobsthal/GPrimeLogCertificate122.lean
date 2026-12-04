import TwinJacobsthal.GPrimeLogCertificate121

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_122 :
    gPrimeLogRoundedRun 31232 256 (451317973322,451318009692)=(451318458297,451318494923) := by
  decide +kernel

theorem gPrimeLogBracket_31488 :
    GPrimeLogBracket 31488 (451318458297,451318494923) :=
  gPrimeLogBracket_step (n:=31232) (k:=256)
    (B:=(451317973322,451318009692)) (C:=(451318458297,451318494923))
    gPrimeLogBracket_31232 gPrimeLogRunCertificate_122

end TwinJacobsthal
