import TwinJacobsthal.GPrimeLogCertificate041

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_042 :
    gPrimeLogRoundedRun 10752 256 (451197017636,451197033526)=(451201097126,451201113272) := by
  decide +kernel

theorem gPrimeLogBracket_11008 :
    GPrimeLogBracket 11008 (451201097126,451201113272) :=
  gPrimeLogBracket_step (n:=10752) (k:=256)
    (B:=(451197017636,451197033526)) (C:=(451201097126,451201113272))
    gPrimeLogBracket_10752 gPrimeLogRunCertificate_042

end TwinJacobsthal
