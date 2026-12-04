import TwinJacobsthal.GPrimeLogCertificate081

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_082 :
    gPrimeLogRoundedRun 20992 256 (451286720351,451286746481)=(451287970877,451287997263) := by
  decide +kernel

theorem gPrimeLogBracket_21248 :
    GPrimeLogBracket 21248 (451287970877,451287997263) :=
  gPrimeLogBracket_step (n:=20992) (k:=256)
    (B:=(451286720351,451286746481)) (C:=(451287970877,451287997263))
    gPrimeLogBracket_20992 gPrimeLogRunCertificate_082

end TwinJacobsthal
