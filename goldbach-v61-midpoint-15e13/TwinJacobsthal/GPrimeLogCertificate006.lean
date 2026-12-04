import TwinJacobsthal.GPrimeLogCertificate005

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_006 :
    gPrimeLogRoundedRun 1536 256 (450090728574,450090735234)=(450285412802,450285419718) := by
  decide +kernel

theorem gPrimeLogBracket_1792 :
    GPrimeLogBracket 1792 (450285412802,450285419718) :=
  gPrimeLogBracket_step (n:=1536) (k:=256)
    (B:=(450090728574,450090735234)) (C:=(450285412802,450285419718))
    gPrimeLogBracket_1536 gPrimeLogRunCertificate_006

end TwinJacobsthal
