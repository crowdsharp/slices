import TwinJacobsthal.GPrimeLogCertificate021

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_022 :
    gPrimeLogRoundedRun 5632 256 (451026952253,451026963022)=(451045749665,451045760690) := by
  decide +kernel

theorem gPrimeLogBracket_5888 :
    GPrimeLogBracket 5888 (451045749665,451045760690) :=
  gPrimeLogBracket_step (n:=5632) (k:=256)
    (B:=(451026952253,451026963022)) (C:=(451045749665,451045760690))
    gPrimeLogBracket_5632 gPrimeLogRunCertificate_022

end TwinJacobsthal
