import TwinJacobsthal.GPrimeLogCertificate100

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_101 :
    gPrimeLogRoundedRun 25856 256 (451304754574,451304785568)=(451305507463,451305538713) := by
  decide +kernel

theorem gPrimeLogBracket_26112 :
    GPrimeLogBracket 26112 (451305507463,451305538713) :=
  gPrimeLogBracket_step (n:=25856) (k:=256)
    (B:=(451304754574,451304785568)) (C:=(451305507463,451305538713))
    gPrimeLogBracket_25856 gPrimeLogRunCertificate_101

end TwinJacobsthal
