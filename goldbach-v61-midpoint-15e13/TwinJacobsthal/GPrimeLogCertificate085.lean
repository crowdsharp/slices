import TwinJacobsthal.GPrimeLogCertificate084

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_085 :
    gPrimeLogRoundedRun 21760 256 (451290255499,451290282397)=(451291298831,451291325985) := by
  decide +kernel

theorem gPrimeLogBracket_22016 :
    GPrimeLogBracket 22016 (451291298831,451291325985) :=
  gPrimeLogBracket_step (n:=21760) (k:=256)
    (B:=(451290255499,451290282397)) (C:=(451291298831,451291325985))
    gPrimeLogBracket_21760 gPrimeLogRunCertificate_085

end TwinJacobsthal
