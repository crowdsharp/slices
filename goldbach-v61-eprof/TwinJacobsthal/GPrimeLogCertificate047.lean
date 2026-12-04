import TwinJacobsthal.GPrimeLogCertificate046

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_047 :
    gPrimeLogRoundedRun 12032 256 (451215764035,451215781205)=(451219454097,451219471523) := by
  decide +kernel

theorem gPrimeLogBracket_12288 :
    GPrimeLogBracket 12288 (451219454097,451219471523) :=
  gPrimeLogBracket_step (n:=12032) (k:=256)
    (B:=(451215764035,451215781205)) (C:=(451219454097,451219471523))
    gPrimeLogBracket_12032 gPrimeLogRunCertificate_047

end TwinJacobsthal
