import TwinJacobsthal.GPrimeLogCertificate069

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_070 :
    gPrimeLogRoundedRun 17920 256 (451270585739,451270608797)=(451272332255,451272355569) := by
  decide +kernel

theorem gPrimeLogBracket_18176 :
    GPrimeLogBracket 18176 (451272332255,451272355569) :=
  gPrimeLogBracket_step (n:=17920) (k:=256)
    (B:=(451270585739,451270608797)) (C:=(451272332255,451272355569))
    gPrimeLogBracket_17920 gPrimeLogRunCertificate_070

end TwinJacobsthal
