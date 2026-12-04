import TwinJacobsthal.GPrimeLogCertificate003

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_004 :
    gPrimeLogRoundedRun 1024 256 (449453029332,449453035456)=(449832228415,449832234819) := by
  decide +kernel

theorem gPrimeLogBracket_1280 :
    GPrimeLogBracket 1280 (449832228415,449832234819) :=
  gPrimeLogBracket_step (n:=1024) (k:=256)
    (B:=(449453029332,449453035456)) (C:=(449832228415,449832234819))
    gPrimeLogBracket_1024 gPrimeLogRunCertificate_004

end TwinJacobsthal
