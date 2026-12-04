import TwinJacobsthal.GPrimeLogCertificate068

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_069 :
    gPrimeLogRoundedRun 17664 256 (451269101973,451269124775)=(451270585739,451270608797) := by
  decide +kernel

theorem gPrimeLogBracket_17920 :
    GPrimeLogBracket 17920 (451270585739,451270608797) :=
  gPrimeLogBracket_step (n:=17664) (k:=256)
    (B:=(451269101973,451269124775)) (C:=(451270585739,451270608797))
    gPrimeLogBracket_17664 gPrimeLogRunCertificate_069

end TwinJacobsthal
