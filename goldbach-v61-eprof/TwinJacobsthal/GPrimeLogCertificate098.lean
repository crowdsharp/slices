import TwinJacobsthal.GPrimeLogCertificate097

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_098 :
    gPrimeLogRoundedRun 25088 256 (451302377172,451302407398)=(451303205973,451303236455) := by
  decide +kernel

theorem gPrimeLogBracket_25344 :
    GPrimeLogBracket 25344 (451303205973,451303236455) :=
  gPrimeLogBracket_step (n:=25088) (k:=256)
    (B:=(451302377172,451302407398)) (C:=(451303205973,451303236455))
    gPrimeLogBracket_25088 gPrimeLogRunCertificate_098

end TwinJacobsthal
