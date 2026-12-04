import TwinJacobsthal.GPrimeLogCertificate060

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_061 :
    gPrimeLogRoundedRun 15616 256 (451254364897,451254385651)=(451256552627,451256573637) := by
  decide +kernel

theorem gPrimeLogBracket_15872 :
    GPrimeLogBracket 15872 (451256552627,451256573637) :=
  gPrimeLogBracket_step (n:=15616) (k:=256)
    (B:=(451254364897,451254385651)) (C:=(451256552627,451256573637))
    gPrimeLogBracket_15616 gPrimeLogRunCertificate_061

end TwinJacobsthal
