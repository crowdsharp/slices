import TwinJacobsthal.GPrimeLogCertificate098

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_099 :
    gPrimeLogRoundedRun 25344 256 (451303205973,451303236455)=(451303925489,451303956227) := by
  decide +kernel

theorem gPrimeLogBracket_25600 :
    GPrimeLogBracket 25600 (451303925489,451303956227) :=
  gPrimeLogBracket_step (n:=25344) (k:=256)
    (B:=(451303205973,451303236455)) (C:=(451303925489,451303956227))
    gPrimeLogBracket_25344 gPrimeLogRunCertificate_099

end TwinJacobsthal
