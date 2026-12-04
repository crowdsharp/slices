import TwinJacobsthal.GPrimeLogCertificate056

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_057 :
    gPrimeLogRoundedRun 14592 256 (451244981678,451245001408)=(451247637709,451247657695) := by
  decide +kernel

theorem gPrimeLogBracket_14848 :
    GPrimeLogBracket 14848 (451247637709,451247657695) :=
  gPrimeLogBracket_step (n:=14592) (k:=256)
    (B:=(451244981678,451245001408)) (C:=(451247637709,451247657695))
    gPrimeLogBracket_14592 gPrimeLogRunCertificate_057

end TwinJacobsthal
