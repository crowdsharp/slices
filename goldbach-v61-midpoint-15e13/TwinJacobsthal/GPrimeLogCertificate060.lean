import TwinJacobsthal.GPrimeLogCertificate059

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_060 :
    gPrimeLogRoundedRun 15360 256 (451252271163,451252291661)=(451254364897,451254385651) := by
  decide +kernel

theorem gPrimeLogBracket_15616 :
    GPrimeLogBracket 15616 (451254364897,451254385651) :=
  gPrimeLogBracket_step (n:=15360) (k:=256)
    (B:=(451252271163,451252291661)) (C:=(451254364897,451254385651))
    gPrimeLogBracket_15360 gPrimeLogRunCertificate_060

end TwinJacobsthal
