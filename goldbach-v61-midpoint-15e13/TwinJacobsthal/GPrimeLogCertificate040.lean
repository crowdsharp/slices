import TwinJacobsthal.GPrimeLogCertificate039

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_040 :
    gPrimeLogRoundedRun 10240 256 (451187582146,451187597524)=(451192584564,451192600198) := by
  decide +kernel

theorem gPrimeLogBracket_10496 :
    GPrimeLogBracket 10496 (451192584564,451192600198) :=
  gPrimeLogBracket_step (n:=10240) (k:=256)
    (B:=(451187582146,451187597524)) (C:=(451192584564,451192600198))
    gPrimeLogBracket_10240 gPrimeLogRunCertificate_040

end TwinJacobsthal
