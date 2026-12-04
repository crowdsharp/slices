import TwinJacobsthal.GPrimeLogCertificate006

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_007 :
    gPrimeLogRoundedRun 1792 256 (450285412802,450285419718)=(450412097925,450412105097) := by
  decide +kernel

theorem gPrimeLogBracket_2048 :
    GPrimeLogBracket 2048 (450412097925,450412105097) :=
  gPrimeLogBracket_step (n:=1792) (k:=256)
    (B:=(450285412802,450285419718)) (C:=(450412097925,450412105097))
    gPrimeLogBracket_1792 gPrimeLogRunCertificate_007

end TwinJacobsthal
