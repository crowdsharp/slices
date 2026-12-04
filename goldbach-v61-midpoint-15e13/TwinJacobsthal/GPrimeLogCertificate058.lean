import TwinJacobsthal.GPrimeLogCertificate057

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_058 :
    gPrimeLogRoundedRun 14848 256 (451247637709,451247657695)=(451249782009,451249802251) := by
  decide +kernel

theorem gPrimeLogBracket_15104 :
    GPrimeLogBracket 15104 (451249782009,451249802251) :=
  gPrimeLogBracket_step (n:=14848) (k:=256)
    (B:=(451247637709,451247657695)) (C:=(451249782009,451249802251))
    gPrimeLogBracket_14848 gPrimeLogRunCertificate_058

end TwinJacobsthal
