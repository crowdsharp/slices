import TwinJacobsthal.GPrimeLogCertificate000

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_001 :
    gPrimeLogRoundedRun 256 256 (443691169539,443691174728)=(447586211409,447586216987) := by
  decide +kernel

theorem gPrimeLogBracket_512 :
    GPrimeLogBracket 512 (447586211409,447586216987) :=
  gPrimeLogBracket_step (n:=256) (k:=256)
    (B:=(443691169539,443691174728)) (C:=(447586211409,447586216987))
    gPrimeLogBracket_256 gPrimeLogRunCertificate_001

end TwinJacobsthal
