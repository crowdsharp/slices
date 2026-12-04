import TwinJacobsthal.GPrimeLogCertificate016

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_017 :
    gPrimeLogRoundedRun 4352 256 (450926175435,450926184924)=(450950456313,450950466058) := by
  decide +kernel

theorem gPrimeLogBracket_4608 :
    GPrimeLogBracket 4608 (450950456313,450950466058) :=
  gPrimeLogBracket_step (n:=4352) (k:=256)
    (B:=(450926175435,450926184924)) (C:=(450950456313,450950466058))
    gPrimeLogBracket_4352 gPrimeLogRunCertificate_017

end TwinJacobsthal
