import TwinJacobsthal.GPrimeLogCertificate082

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_083 :
    gPrimeLogRoundedRun 21248 256 (451287970877,451287997263)=(451289060383,451289087025) := by
  decide +kernel

theorem gPrimeLogBracket_21504 :
    GPrimeLogBracket 21504 (451289060383,451289087025) :=
  gPrimeLogBracket_step (n:=21248) (k:=256)
    (B:=(451287970877,451287997263)) (C:=(451289060383,451289087025))
    gPrimeLogBracket_21248 gPrimeLogRunCertificate_083

end TwinJacobsthal
