import TwinJacobsthal.GPrimeLogCertificate105

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_106 :
    gPrimeLogRoundedRun 27136 256 (451308526158,451308558432)=(451309020880,451309053410) := by
  decide +kernel

theorem gPrimeLogBracket_27392 :
    GPrimeLogBracket 27392 (451309020880,451309053410) :=
  gPrimeLogBracket_step (n:=27136) (k:=256)
    (B:=(451308526158,451308558432)) (C:=(451309020880,451309053410))
    gPrimeLogBracket_27136 gPrimeLogRunCertificate_106

end TwinJacobsthal
