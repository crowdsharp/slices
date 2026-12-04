import TwinJacobsthal.GPrimeLogCertificate122

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_123 :
    gPrimeLogRoundedRun 31488 256 (451318458297,451318494923)=(451318997285,451319034167) := by
  decide +kernel

theorem gPrimeLogBracket_31744 :
    GPrimeLogBracket 31744 (451318997285,451319034167) :=
  gPrimeLogBracket_step (n:=31488) (k:=256)
    (B:=(451318458297,451318494923)) (C:=(451318997285,451319034167))
    gPrimeLogBracket_31488 gPrimeLogRunCertificate_123

end TwinJacobsthal
