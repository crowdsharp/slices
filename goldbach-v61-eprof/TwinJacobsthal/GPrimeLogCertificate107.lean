import TwinJacobsthal.GPrimeLogCertificate106

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_107 :
    gPrimeLogRoundedRun 27392 256 (451309020880,451309053410)=(451309642242,451309675028) := by
  decide +kernel

theorem gPrimeLogBracket_27648 :
    GPrimeLogBracket 27648 (451309642242,451309675028) :=
  gPrimeLogBracket_step (n:=27392) (k:=256)
    (B:=(451309020880,451309053410)) (C:=(451309642242,451309675028))
    gPrimeLogBracket_27392 gPrimeLogRunCertificate_107

end TwinJacobsthal
