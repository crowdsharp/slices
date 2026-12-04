import TwinJacobsthal.GPrimeLogCertificate072

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_073 :
    gPrimeLogRoundedRun 18688 256 (451275289738,451275313564)=(451276458875,451276482957) := by
  decide +kernel

theorem gPrimeLogBracket_18944 :
    GPrimeLogBracket 18944 (451276458875,451276482957) :=
  gPrimeLogBracket_step (n:=18688) (k:=256)
    (B:=(451275289738,451275313564)) (C:=(451276458875,451276482957))
    gPrimeLogBracket_18688 gPrimeLogRunCertificate_073

end TwinJacobsthal
