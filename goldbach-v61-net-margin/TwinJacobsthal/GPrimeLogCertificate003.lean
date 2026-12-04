import TwinJacobsthal.GPrimeLogCertificate002

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_003 :
    gPrimeLogRoundedRun 768 256 (448816908719,448816914586)=(449453029332,449453035456) := by
  decide +kernel

theorem gPrimeLogBracket_1024 :
    GPrimeLogBracket 1024 (449453029332,449453035456) :=
  gPrimeLogBracket_step (n:=768) (k:=256)
    (B:=(448816908719,448816914586)) (C:=(449453029332,449453035456))
    gPrimeLogBracket_768 gPrimeLogRunCertificate_003

end TwinJacobsthal
