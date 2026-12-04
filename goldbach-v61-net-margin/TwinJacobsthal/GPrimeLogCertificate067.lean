import TwinJacobsthal.GPrimeLogCertificate066

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_067 :
    gPrimeLogRoundedRun 17152 256 (451265621753,451265644043)=(451267384801,451267407347) := by
  decide +kernel

theorem gPrimeLogBracket_17408 :
    GPrimeLogBracket 17408 (451267384801,451267407347) :=
  gPrimeLogBracket_step (n:=17152) (k:=256)
    (B:=(451265621753,451265644043)) (C:=(451267384801,451267407347))
    gPrimeLogBracket_17152 gPrimeLogRunCertificate_067

end TwinJacobsthal
