import TwinJacobsthal.GPrimeLogCertificate010

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_011 :
    gPrimeLogRoundedRun 2816 256 (450681087376,450681095323)=(450736545180,450736553383) := by
  decide +kernel

theorem gPrimeLogBracket_3072 :
    GPrimeLogBracket 3072 (450736545180,450736553383) :=
  gPrimeLogBracket_step (n:=2816) (k:=256)
    (B:=(450681087376,450681095323)) (C:=(450736545180,450736553383))
    gPrimeLogBracket_2816 gPrimeLogRunCertificate_011

end TwinJacobsthal
