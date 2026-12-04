import TwinJacobsthal.GPrimeLogCertificate017

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_018 :
    gPrimeLogRoundedRun 4608 256 (450950456313,450950466058)=(450971666072,450971676073) := by
  decide +kernel

theorem gPrimeLogBracket_4864 :
    GPrimeLogBracket 4864 (450971666072,450971676073) :=
  gPrimeLogBracket_step (n:=4608) (k:=256)
    (B:=(450950456313,450950466058)) (C:=(450971666072,450971676073))
    gPrimeLogBracket_4608 gPrimeLogRunCertificate_018

end TwinJacobsthal
