import TwinJacobsthal.GPrimeLogCertificate063

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_064 :
    gPrimeLogRoundedRun 16384 256 (451260432650,451260454172)=(451262142198,451262163976) := by
  decide +kernel

theorem gPrimeLogBracket_16640 :
    GPrimeLogBracket 16640 (451262142198,451262163976) :=
  gPrimeLogBracket_step (n:=16384) (k:=256)
    (B:=(451260432650,451260454172)) (C:=(451262142198,451262163976))
    gPrimeLogBracket_16384 gPrimeLogRunCertificate_064

end TwinJacobsthal
