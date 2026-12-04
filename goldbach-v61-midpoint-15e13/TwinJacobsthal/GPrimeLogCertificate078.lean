import TwinJacobsthal.GPrimeLogCertificate077

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_078 :
    gPrimeLogRoundedRun 19968 256 (451281833156,451281858262)=(451283257209,451283282571) := by
  decide +kernel

theorem gPrimeLogBracket_20224 :
    GPrimeLogBracket 20224 (451283257209,451283282571) :=
  gPrimeLogBracket_step (n:=19968) (k:=256)
    (B:=(451281833156,451281858262)) (C:=(451283257209,451283282571))
    gPrimeLogBracket_19968 gPrimeLogRunCertificate_078

end TwinJacobsthal
