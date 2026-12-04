import TwinJacobsthal.GPrimeLogCertificate058

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_059 :
    gPrimeLogRoundedRun 15104 256 (451249782009,451249802251)=(451252271163,451252291661) := by
  decide +kernel

theorem gPrimeLogBracket_15360 :
    GPrimeLogBracket 15360 (451252271163,451252291661) :=
  gPrimeLogBracket_step (n:=15104) (k:=256)
    (B:=(451249782009,451249802251)) (C:=(451252271163,451252291661))
    gPrimeLogBracket_15104 gPrimeLogRunCertificate_059

end TwinJacobsthal
