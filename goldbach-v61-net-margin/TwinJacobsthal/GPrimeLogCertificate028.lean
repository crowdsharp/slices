import TwinJacobsthal.GPrimeLogCertificate027

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_028 :
    gPrimeLogRoundedRun 7168 256 (451104234799,451104247104)=(451112620333,451112632894) := by
  decide +kernel

theorem gPrimeLogBracket_7424 :
    GPrimeLogBracket 7424 (451112620333,451112632894) :=
  gPrimeLogBracket_step (n:=7168) (k:=256)
    (B:=(451104234799,451104247104)) (C:=(451112620333,451112632894))
    gPrimeLogBracket_7168 gPrimeLogRunCertificate_028

end TwinJacobsthal
