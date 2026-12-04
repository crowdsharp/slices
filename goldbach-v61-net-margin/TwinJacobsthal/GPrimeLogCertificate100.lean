import TwinJacobsthal.GPrimeLogCertificate099

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_100 :
    gPrimeLogRoundedRun 25600 256 (451303925489,451303956227)=(451304754574,451304785568) := by
  decide +kernel

theorem gPrimeLogBracket_25856 :
    GPrimeLogBracket 25856 (451304754574,451304785568) :=
  gPrimeLogBracket_step (n:=25600) (k:=256)
    (B:=(451303925489,451303956227)) (C:=(451304754574,451304785568))
    gPrimeLogBracket_25600 gPrimeLogRunCertificate_100

end TwinJacobsthal
