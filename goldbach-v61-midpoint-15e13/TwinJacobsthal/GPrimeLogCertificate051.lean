import TwinJacobsthal.GPrimeLogCertificate050

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_051 :
    gPrimeLogRoundedRun 13056 256 (451229573785,451229591979)=(451232302630,451232321080) := by
  decide +kernel

theorem gPrimeLogBracket_13312 :
    GPrimeLogBracket 13312 (451232302630,451232321080) :=
  gPrimeLogBracket_step (n:=13056) (k:=256)
    (B:=(451229573785,451229591979)) (C:=(451232302630,451232321080))
    gPrimeLogBracket_13056 gPrimeLogRunCertificate_051

end TwinJacobsthal
