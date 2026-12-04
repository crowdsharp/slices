import TwinJacobsthal.GPrimeLogCertificate037

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_038 :
    gPrimeLogRoundedRun 9728 256 (451177384912,451177399778)=(451183075651,451183090773) := by
  decide +kernel

theorem gPrimeLogBracket_9984 :
    GPrimeLogBracket 9984 (451183075651,451183090773) :=
  gPrimeLogBracket_step (n:=9728) (k:=256)
    (B:=(451177384912,451177399778)) (C:=(451183075651,451183090773))
    gPrimeLogBracket_9728 gPrimeLogRunCertificate_038

end TwinJacobsthal
