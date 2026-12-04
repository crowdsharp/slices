import TwinJacobsthal.GPrimeLogCertificate071

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_072 :
    gPrimeLogRoundedRun 18432 256 (451273974206,451273997776)=(451275289738,451275313564) := by
  decide +kernel

theorem gPrimeLogBracket_18688 :
    GPrimeLogBracket 18688 (451275289738,451275313564) :=
  gPrimeLogBracket_step (n:=18432) (k:=256)
    (B:=(451273974206,451273997776)) (C:=(451275289738,451275313564))
    gPrimeLogBracket_18432 gPrimeLogRunCertificate_072

end TwinJacobsthal
