import TwinJacobsthal.GPrimeLogCertificate008

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_009 :
    gPrimeLogRoundedRun 2304 256 (450519644984,450519652419)=(450607167155,450607174846) := by
  decide +kernel

theorem gPrimeLogBracket_2560 :
    GPrimeLogBracket 2560 (450607167155,450607174846) :=
  gPrimeLogBracket_step (n:=2304) (k:=256)
    (B:=(450519644984,450519652419)) (C:=(450607167155,450607174846))
    gPrimeLogBracket_2304 gPrimeLogRunCertificate_009

end TwinJacobsthal
