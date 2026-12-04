import TwinJacobsthal.GPrimeLogCertificate088

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_089 :
    gPrimeLogRoundedRun 22784 256 (451294494594,451294522516)=(451295449628,451295477806) := by
  decide +kernel

theorem gPrimeLogBracket_23040 :
    GPrimeLogBracket 23040 (451295449628,451295477806) :=
  gPrimeLogBracket_step (n:=22784) (k:=256)
    (B:=(451294494594,451294522516)) (C:=(451295449628,451295477806))
    gPrimeLogBracket_22784 gPrimeLogRunCertificate_089

end TwinJacobsthal
