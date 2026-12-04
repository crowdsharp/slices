import TwinJacobsthal.GPrimeLogCertificate064

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_065 :
    gPrimeLogRoundedRun 16640 256 (451262142198,451262163976)=(451263804329,451263826363) := by
  decide +kernel

theorem gPrimeLogBracket_16896 :
    GPrimeLogBracket 16896 (451263804329,451263826363) :=
  gPrimeLogBracket_step (n:=16640) (k:=256)
    (B:=(451262142198,451262163976)) (C:=(451263804329,451263826363))
    gPrimeLogBracket_16640 gPrimeLogRunCertificate_065

end TwinJacobsthal
