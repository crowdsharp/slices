import TwinJacobsthal.GPrimeLogCertificate055

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_056 :
    gPrimeLogRoundedRun 14336 256 (451242418375,451242437849)=(451244981678,451245001408) := by
  decide +kernel

theorem gPrimeLogBracket_14592 :
    GPrimeLogBracket 14592 (451244981678,451245001408) :=
  gPrimeLogBracket_step (n:=14336) (k:=256)
    (B:=(451242418375,451242437849)) (C:=(451244981678,451245001408))
    gPrimeLogBracket_14336 gPrimeLogRunCertificate_056

end TwinJacobsthal
