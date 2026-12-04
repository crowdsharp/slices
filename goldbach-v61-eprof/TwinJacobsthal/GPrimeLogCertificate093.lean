import TwinJacobsthal.GPrimeLogCertificate092

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_093 :
    gPrimeLogRoundedRun 23808 256 (451298237484,451298266430)=(451299258538,451299287740) := by
  decide +kernel

theorem gPrimeLogBracket_24064 :
    GPrimeLogBracket 24064 (451299258538,451299287740) :=
  gPrimeLogBracket_step (n:=23808) (k:=256)
    (B:=(451298237484,451298266430)) (C:=(451299258538,451299287740))
    gPrimeLogBracket_23808 gPrimeLogRunCertificate_093

end TwinJacobsthal
