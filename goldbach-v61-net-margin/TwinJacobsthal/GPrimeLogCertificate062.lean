import TwinJacobsthal.GPrimeLogCertificate061

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_062 :
    gPrimeLogRoundedRun 15872 256 (451256552627,451256573637)=(451258746334,451258767600) := by
  decide +kernel

theorem gPrimeLogBracket_16128 :
    GPrimeLogBracket 16128 (451258746334,451258767600) :=
  gPrimeLogBracket_step (n:=15872) (k:=256)
    (B:=(451256552627,451256573637)) (C:=(451258746334,451258767600))
    gPrimeLogBracket_15872 gPrimeLogRunCertificate_062

end TwinJacobsthal
