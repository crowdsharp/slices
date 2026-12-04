import TwinJacobsthal.GPrimeLogCertificate094

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_095 :
    gPrimeLogRoundedRun 24320 256 (451300122800,451300152258)=(451300934271,451300963985) := by
  decide +kernel

theorem gPrimeLogBracket_24576 :
    GPrimeLogBracket 24576 (451300934271,451300963985) :=
  gPrimeLogBracket_step (n:=24320) (k:=256)
    (B:=(451300122800,451300152258)) (C:=(451300934271,451300963985))
    gPrimeLogBracket_24320 gPrimeLogRunCertificate_095

end TwinJacobsthal
