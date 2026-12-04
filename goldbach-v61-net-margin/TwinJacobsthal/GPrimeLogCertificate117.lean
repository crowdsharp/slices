import TwinJacobsthal.GPrimeLogCertificate116

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_117 :
    gPrimeLogRoundedRun 29952 256 (451315260518,451315295608)=(451315829795,451315865141) := by
  decide +kernel

theorem gPrimeLogBracket_30208 :
    GPrimeLogBracket 30208 (451315829795,451315865141) :=
  gPrimeLogBracket_step (n:=29952) (k:=256)
    (B:=(451315260518,451315295608)) (C:=(451315829795,451315865141))
    gPrimeLogBracket_29952 gPrimeLogRunCertificate_117

end TwinJacobsthal
