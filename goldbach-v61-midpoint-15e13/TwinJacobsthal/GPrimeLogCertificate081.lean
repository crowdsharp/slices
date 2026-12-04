import TwinJacobsthal.GPrimeLogCertificate080

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_081 :
    gPrimeLogRoundedRun 20736 256 (451285531767,451285557641)=(451286720351,451286746481) := by
  decide +kernel

theorem gPrimeLogBracket_20992 :
    GPrimeLogBracket 20992 (451286720351,451286746481) :=
  gPrimeLogBracket_step (n:=20736) (k:=256)
    (B:=(451285531767,451285557641)) (C:=(451286720351,451286746481))
    gPrimeLogBracket_20736 gPrimeLogRunCertificate_081

end TwinJacobsthal
