import TwinJacobsthal.GPrimeLogCertificate117

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_118 :
    gPrimeLogRoundedRun 30208 256 (451315829795,451315865141)=(451316301123,451316336725) := by
  decide +kernel

theorem gPrimeLogBracket_30464 :
    GPrimeLogBracket 30464 (451316301123,451316336725) :=
  gPrimeLogBracket_step (n:=30208) (k:=256)
    (B:=(451315829795,451315865141)) (C:=(451316301123,451316336725))
    gPrimeLogBracket_30208 gPrimeLogRunCertificate_118

end TwinJacobsthal
