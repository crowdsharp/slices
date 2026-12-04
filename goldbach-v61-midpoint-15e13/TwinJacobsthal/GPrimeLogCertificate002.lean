import TwinJacobsthal.GPrimeLogCertificate001

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_002 :
    gPrimeLogRoundedRun 512 256 (447586211409,447586216987)=(448816908719,448816914586) := by
  decide +kernel

theorem gPrimeLogBracket_768 :
    GPrimeLogBracket 768 (448816908719,448816914586) :=
  gPrimeLogBracket_step (n:=512) (k:=256)
    (B:=(447586211409,447586216987)) (C:=(448816908719,448816914586))
    gPrimeLogBracket_512 gPrimeLogRunCertificate_002

end TwinJacobsthal
