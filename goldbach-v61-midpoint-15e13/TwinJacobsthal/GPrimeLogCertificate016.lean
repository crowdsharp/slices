import TwinJacobsthal.GPrimeLogCertificate015

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_016 :
    gPrimeLogRoundedRun 4096 256 (450898069954,450898079183)=(450926175435,450926184924) := by
  decide +kernel

theorem gPrimeLogBracket_4352 :
    GPrimeLogBracket 4352 (450926175435,450926184924) :=
  gPrimeLogBracket_step (n:=4096) (k:=256)
    (B:=(450898069954,450898079183)) (C:=(450926175435,450926184924))
    gPrimeLogBracket_4096 gPrimeLogRunCertificate_016

end TwinJacobsthal
