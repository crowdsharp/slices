import TwinJacobsthal.GPrimeLogCertificate014

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_015 :
    gPrimeLogRoundedRun 3840 256 (450864323625,450864332598)=(450898069954,450898079183) := by
  decide +kernel

theorem gPrimeLogBracket_4096 :
    GPrimeLogBracket 4096 (450898069954,450898079183) :=
  gPrimeLogBracket_step (n:=3840) (k:=256)
    (B:=(450864323625,450864332598)) (C:=(450898069954,450898079183))
    gPrimeLogBracket_3840 gPrimeLogRunCertificate_015

end TwinJacobsthal
