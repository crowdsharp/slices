import TwinJacobsthal.GPrimeLogCertificate089

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_090 :
    gPrimeLogRoundedRun 23040 256 (451295449628,451295477806)=(451296424159,451296452593) := by
  decide +kernel

theorem gPrimeLogBracket_23296 :
    GPrimeLogBracket 23296 (451296424159,451296452593) :=
  gPrimeLogBracket_step (n:=23040) (k:=256)
    (B:=(451295449628,451295477806)) (C:=(451296424159,451296452593))
    gPrimeLogBracket_23040 gPrimeLogRunCertificate_090

end TwinJacobsthal
