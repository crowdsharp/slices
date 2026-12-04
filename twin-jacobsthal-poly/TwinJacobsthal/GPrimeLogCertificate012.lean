import TwinJacobsthal.GPrimeLogCertificate011

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_012 :
    gPrimeLogRoundedRun 3072 256 (450736545180,450736553383)=(450782130560,450782139020) := by
  decide +kernel

theorem gPrimeLogBracket_3328 :
    GPrimeLogBracket 3328 (450782130560,450782139020) :=
  gPrimeLogBracket_step (n:=3072) (k:=256)
    (B:=(450736545180,450736553383)) (C:=(450782130560,450782139020))
    gPrimeLogBracket_3072 gPrimeLogRunCertificate_012

end TwinJacobsthal
