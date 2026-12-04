import TwinJacobsthal.GPrimeLogCertificate083

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_084 :
    gPrimeLogRoundedRun 21504 256 (451289060383,451289087025)=(451290255499,451290282397) := by
  decide +kernel

theorem gPrimeLogBracket_21760 :
    GPrimeLogBracket 21760 (451290255499,451290282397) :=
  gPrimeLogBracket_step (n:=21504) (k:=256)
    (B:=(451289060383,451289087025)) (C:=(451290255499,451290282397))
    gPrimeLogBracket_21504 gPrimeLogRunCertificate_084

end TwinJacobsthal
