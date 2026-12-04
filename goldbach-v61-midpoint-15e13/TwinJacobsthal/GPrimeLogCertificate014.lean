import TwinJacobsthal.GPrimeLogCertificate013

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_014 :
    gPrimeLogRoundedRun 3584 256 (450828454950,450828463666)=(450864323625,450864332598) := by
  decide +kernel

theorem gPrimeLogBracket_3840 :
    GPrimeLogBracket 3840 (450864323625,450864332598) :=
  gPrimeLogBracket_step (n:=3584) (k:=256)
    (B:=(450828454950,450828463666)) (C:=(450864323625,450864332598))
    gPrimeLogBracket_3584 gPrimeLogRunCertificate_014

end TwinJacobsthal
