import TwinJacobsthal.GPrimeLogCertificate062

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_063 :
    gPrimeLogRoundedRun 16128 256 (451258746334,451258767600)=(451260432650,451260454172) := by
  decide +kernel

theorem gPrimeLogBracket_16384 :
    GPrimeLogBracket 16384 (451260432650,451260454172) :=
  gPrimeLogBracket_step (n:=16128) (k:=256)
    (B:=(451258746334,451258767600)) (C:=(451260432650,451260454172))
    gPrimeLogBracket_16128 gPrimeLogRunCertificate_063

end TwinJacobsthal
