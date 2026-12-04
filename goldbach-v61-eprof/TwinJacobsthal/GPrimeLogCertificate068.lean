import TwinJacobsthal.GPrimeLogCertificate067

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_068 :
    gPrimeLogRoundedRun 17408 256 (451267384801,451267407347)=(451269101973,451269124775) := by
  decide +kernel

theorem gPrimeLogBracket_17664 :
    GPrimeLogBracket 17664 (451269101973,451269124775) :=
  gPrimeLogBracket_step (n:=17408) (k:=256)
    (B:=(451267384801,451267407347)) (C:=(451269101973,451269124775))
    gPrimeLogBracket_17408 gPrimeLogRunCertificate_068

end TwinJacobsthal
