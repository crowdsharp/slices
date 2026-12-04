import TwinJacobsthal.GPrimeLogCertificate028

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_029 :
    gPrimeLogRoundedRun 7424 256 (451112620333,451112632894)=(451122647579,451122660396) := by
  decide +kernel

theorem gPrimeLogBracket_7680 :
    GPrimeLogBracket 7680 (451122647579,451122660396) :=
  gPrimeLogBracket_step (n:=7424) (k:=256)
    (B:=(451112620333,451112632894)) (C:=(451122647579,451122660396))
    gPrimeLogBracket_7424 gPrimeLogRunCertificate_029

end TwinJacobsthal
