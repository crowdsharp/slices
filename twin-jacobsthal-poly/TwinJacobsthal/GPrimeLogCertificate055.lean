import TwinJacobsthal.GPrimeLogCertificate054

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_055 :
    gPrimeLogRoundedRun 14080 256 (451240333370,451240352588)=(451242418375,451242437849) := by
  decide +kernel

theorem gPrimeLogBracket_14336 :
    GPrimeLogBracket 14336 (451242418375,451242437849) :=
  gPrimeLogBracket_step (n:=14080) (k:=256)
    (B:=(451240333370,451240352588)) (C:=(451242418375,451242437849))
    gPrimeLogBracket_14080 gPrimeLogRunCertificate_055

end TwinJacobsthal
