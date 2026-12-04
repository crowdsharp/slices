import TwinJacobsthal.GPrimeLogCertificate022

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_023 :
    gPrimeLogRoundedRun 5888 256 (451045749665,451045760690)=(451058190543,451058201824) := by
  decide +kernel

theorem gPrimeLogBracket_6144 :
    GPrimeLogBracket 6144 (451058190543,451058201824) :=
  gPrimeLogBracket_step (n:=5888) (k:=256)
    (B:=(451045749665,451045760690)) (C:=(451058190543,451058201824))
    gPrimeLogBracket_5888 gPrimeLogRunCertificate_023

end TwinJacobsthal
