import TwinJacobsthal.GPrimeLogCertificate012

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_013 :
    gPrimeLogRoundedRun 3328 256 (450782130560,450782139020)=(450828454950,450828463666) := by
  decide +kernel

theorem gPrimeLogBracket_3584 :
    GPrimeLogBracket 3584 (450828454950,450828463666) :=
  gPrimeLogBracket_step (n:=3328) (k:=256)
    (B:=(450782130560,450782139020)) (C:=(450828454950,450828463666))
    gPrimeLogBracket_3328 gPrimeLogRunCertificate_013

end TwinJacobsthal
