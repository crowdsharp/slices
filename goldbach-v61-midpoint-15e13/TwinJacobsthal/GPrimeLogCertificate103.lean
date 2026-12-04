import TwinJacobsthal.GPrimeLogCertificate102

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_103 :
    gPrimeLogRoundedRun 26368 256 (451306276123,451306307629)=(451306915399,451306947161) := by
  decide +kernel

theorem gPrimeLogBracket_26624 :
    GPrimeLogBracket 26624 (451306915399,451306947161) :=
  gPrimeLogBracket_step (n:=26368) (k:=256)
    (B:=(451306276123,451306307629)) (C:=(451306915399,451306947161))
    gPrimeLogBracket_26368 gPrimeLogRunCertificate_103

end TwinJacobsthal
