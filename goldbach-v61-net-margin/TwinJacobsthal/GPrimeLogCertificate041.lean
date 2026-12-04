import TwinJacobsthal.GPrimeLogCertificate040

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_041 :
    gPrimeLogRoundedRun 10496 256 (451192584564,451192600198)=(451197017636,451197033526) := by
  decide +kernel

theorem gPrimeLogBracket_10752 :
    GPrimeLogBracket 10752 (451197017636,451197033526) :=
  gPrimeLogBracket_step (n:=10496) (k:=256)
    (B:=(451192584564,451192600198)) (C:=(451197017636,451197033526))
    gPrimeLogBracket_10496 gPrimeLogRunCertificate_041

end TwinJacobsthal
