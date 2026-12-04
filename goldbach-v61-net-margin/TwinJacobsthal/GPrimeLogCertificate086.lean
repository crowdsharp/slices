import TwinJacobsthal.GPrimeLogCertificate085

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_086 :
    gPrimeLogRoundedRun 22016 256 (451291298831,451291325985)=(451292402324,451292429734) := by
  decide +kernel

theorem gPrimeLogBracket_22272 :
    GPrimeLogBracket 22272 (451292402324,451292429734) :=
  gPrimeLogBracket_step (n:=22016) (k:=256)
    (B:=(451291298831,451291325985)) (C:=(451292402324,451292429734))
    gPrimeLogBracket_22016 gPrimeLogRunCertificate_086

end TwinJacobsthal
