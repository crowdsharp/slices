import TwinJacobsthal.GPrimeLogCertificate049

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_050 :
    gPrimeLogRoundedRun 12800 256 (451226292196,451226310134)=(451229573785,451229591979) := by
  decide +kernel

theorem gPrimeLogBracket_13056 :
    GPrimeLogBracket 13056 (451229573785,451229591979) :=
  gPrimeLogBracket_step (n:=12800) (k:=256)
    (B:=(451226292196,451226310134)) (C:=(451229573785,451229591979))
    gPrimeLogBracket_12800 gPrimeLogRunCertificate_050

end TwinJacobsthal
