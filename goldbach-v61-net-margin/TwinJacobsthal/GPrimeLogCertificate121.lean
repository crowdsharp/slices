import TwinJacobsthal.GPrimeLogCertificate120

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_121 :
    gPrimeLogRoundedRun 30976 256 (451317396249,451317432363)=(451317973322,451318009692) := by
  decide +kernel

theorem gPrimeLogBracket_31232 :
    GPrimeLogBracket 31232 (451317973322,451318009692) :=
  gPrimeLogBracket_step (n:=30976) (k:=256)
    (B:=(451317396249,451317432363)) (C:=(451317973322,451318009692))
    gPrimeLogBracket_30976 gPrimeLogRunCertificate_121

end TwinJacobsthal
