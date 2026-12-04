import TwinJacobsthal.GPrimeLogCertificate070

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_071 :
    gPrimeLogRoundedRun 18176 256 (451272332255,451272355569)=(451273974206,451273997776) := by
  decide +kernel

theorem gPrimeLogBracket_18432 :
    GPrimeLogBracket 18432 (451273974206,451273997776) :=
  gPrimeLogBracket_step (n:=18176) (k:=256)
    (B:=(451272332255,451272355569)) (C:=(451273974206,451273997776))
    gPrimeLogBracket_18176 gPrimeLogRunCertificate_071

end TwinJacobsthal
