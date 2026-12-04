import TwinJacobsthal.GPrimeLogCertificate024

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_025 :
    gPrimeLogRoundedRun 6400 256 (451072815037,451072826574)=(451082277555,451082289348) := by
  decide +kernel

theorem gPrimeLogBracket_6656 :
    GPrimeLogBracket 6656 (451082277555,451082289348) :=
  gPrimeLogBracket_step (n:=6400) (k:=256)
    (B:=(451072815037,451072826574)) (C:=(451082277555,451082289348))
    gPrimeLogBracket_6400 gPrimeLogRunCertificate_025

end TwinJacobsthal
