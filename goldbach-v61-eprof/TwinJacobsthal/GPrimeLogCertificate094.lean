import TwinJacobsthal.GPrimeLogCertificate093

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_094 :
    gPrimeLogRoundedRun 24064 256 (451299258538,451299287740)=(451300122800,451300152258) := by
  decide +kernel

theorem gPrimeLogBracket_24320 :
    GPrimeLogBracket 24320 (451300122800,451300152258) :=
  gPrimeLogBracket_step (n:=24064) (k:=256)
    (B:=(451299258538,451299287740)) (C:=(451300122800,451300152258))
    gPrimeLogBracket_24064 gPrimeLogRunCertificate_094

end TwinJacobsthal
