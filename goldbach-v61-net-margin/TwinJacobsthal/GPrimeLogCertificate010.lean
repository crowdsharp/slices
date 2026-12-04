import TwinJacobsthal.GPrimeLogCertificate009

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_010 :
    gPrimeLogRoundedRun 2560 256 (450607167155,450607174846)=(450681087376,450681095323) := by
  decide +kernel

theorem gPrimeLogBracket_2816 :
    GPrimeLogBracket 2816 (450681087376,450681095323) :=
  gPrimeLogBracket_step (n:=2560) (k:=256)
    (B:=(450607167155,450607174846)) (C:=(450681087376,450681095323))
    gPrimeLogBracket_2560 gPrimeLogRunCertificate_010

end TwinJacobsthal
