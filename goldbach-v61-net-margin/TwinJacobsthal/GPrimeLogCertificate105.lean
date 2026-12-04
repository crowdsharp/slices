import TwinJacobsthal.GPrimeLogCertificate104

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_105 :
    gPrimeLogRoundedRun 26880 256 (451307770629,451307802647)=(451308526158,451308558432) := by
  decide +kernel

theorem gPrimeLogBracket_27136 :
    GPrimeLogBracket 27136 (451308526158,451308558432) :=
  gPrimeLogBracket_step (n:=26880) (k:=256)
    (B:=(451307770629,451307802647)) (C:=(451308526158,451308558432))
    gPrimeLogBracket_26880 gPrimeLogRunCertificate_105

end TwinJacobsthal
