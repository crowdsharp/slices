import TwinJacobsthal.GPrimeLogCertificate101

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_102 :
    gPrimeLogRoundedRun 26112 256 (451305507463,451305538713)=(451306276123,451306307629) := by
  decide +kernel

theorem gPrimeLogBracket_26368 :
    GPrimeLogBracket 26368 (451306276123,451306307629) :=
  gPrimeLogBracket_step (n:=26112) (k:=256)
    (B:=(451305507463,451305538713)) (C:=(451306276123,451306307629))
    gPrimeLogBracket_26112 gPrimeLogRunCertificate_102

end TwinJacobsthal
