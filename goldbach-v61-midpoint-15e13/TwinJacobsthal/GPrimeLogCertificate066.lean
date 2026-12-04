import TwinJacobsthal.GPrimeLogCertificate065

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_066 :
    gPrimeLogRoundedRun 16896 256 (451263804329,451263826363)=(451265621753,451265644043) := by
  decide +kernel

theorem gPrimeLogBracket_17152 :
    GPrimeLogBracket 17152 (451265621753,451265644043) :=
  gPrimeLogBracket_step (n:=16896) (k:=256)
    (B:=(451263804329,451263826363)) (C:=(451265621753,451265644043))
    gPrimeLogBracket_16896 gPrimeLogRunCertificate_066

end TwinJacobsthal
