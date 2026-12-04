import TwinJacobsthal.GPrimeLogCertificate087

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_088 :
    gPrimeLogRoundedRun 22528 256 (451293361853,451293389519)=(451294494594,451294522516) := by
  decide +kernel

theorem gPrimeLogBracket_22784 :
    GPrimeLogBracket 22784 (451294494594,451294522516) :=
  gPrimeLogBracket_step (n:=22528) (k:=256)
    (B:=(451293361853,451293389519)) (C:=(451294494594,451294522516))
    gPrimeLogBracket_22528 gPrimeLogRunCertificate_088

end TwinJacobsthal
