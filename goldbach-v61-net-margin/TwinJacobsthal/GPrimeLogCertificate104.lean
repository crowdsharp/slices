import TwinJacobsthal.GPrimeLogCertificate103

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_104 :
    gPrimeLogRoundedRun 26624 256 (451306915399,451306947161)=(451307770629,451307802647) := by
  decide +kernel

theorem gPrimeLogBracket_26880 :
    GPrimeLogBracket 26880 (451307770629,451307802647) :=
  gPrimeLogBracket_step (n:=26624) (k:=256)
    (B:=(451306915399,451306947161)) (C:=(451307770629,451307802647))
    gPrimeLogBracket_26624 gPrimeLogRunCertificate_104

end TwinJacobsthal
