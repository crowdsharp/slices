import TwinJacobsthal.GPrimeLogRounding

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_000 :
    gPrimeLogRoundedRun 0 256 (0,0)=(443691169539,443691174728) := by
  decide +kernel

theorem gPrimeLogBracket_256 :
    GPrimeLogBracket 256 (443691169539,443691174728) :=
  gPrimeLogBracket_step (n:=0) (k:=256)
    (B:=(0,0)) (C:=(443691169539,443691174728))
    gPrimeLogBracket_zero gPrimeLogRunCertificate_000

end TwinJacobsthal
