import TwinJacobsthal.GPrimeLogCertificate038

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_039 :
    gPrimeLogRoundedRun 9984 256 (451183075651,451183090773)=(451187582146,451187597524) := by
  decide +kernel

theorem gPrimeLogBracket_10240 :
    GPrimeLogBracket 10240 (451187582146,451187597524) :=
  gPrimeLogBracket_step (n:=9984) (k:=256)
    (B:=(451183075651,451183090773)) (C:=(451187582146,451187597524))
    gPrimeLogBracket_9984 gPrimeLogRunCertificate_039

end TwinJacobsthal
