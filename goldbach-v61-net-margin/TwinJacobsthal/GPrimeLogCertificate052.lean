import TwinJacobsthal.GPrimeLogCertificate051

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_052 :
    gPrimeLogRoundedRun 13312 256 (451232302630,451232321080)=(451234936146,451234954852) := by
  decide +kernel

theorem gPrimeLogBracket_13568 :
    GPrimeLogBracket 13568 (451234936146,451234954852) :=
  gPrimeLogBracket_step (n:=13312) (k:=256)
    (B:=(451232302630,451232321080)) (C:=(451234936146,451234954852))
    gPrimeLogBracket_13312 gPrimeLogRunCertificate_052

end TwinJacobsthal
