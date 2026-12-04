import TwinJacobsthal.GPrimeLogCertificate091

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_092 :
    gPrimeLogRoundedRun 23552 256 (451297194656,451297223346)=(451298237484,451298266430) := by
  decide +kernel

theorem gPrimeLogBracket_23808 :
    GPrimeLogBracket 23808 (451298237484,451298266430) :=
  gPrimeLogBracket_step (n:=23552) (k:=256)
    (B:=(451297194656,451297223346)) (C:=(451298237484,451298266430))
    gPrimeLogBracket_23552 gPrimeLogRunCertificate_092

end TwinJacobsthal
