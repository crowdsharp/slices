import TwinJacobsthal.GPrimeLogCertificate045

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_046 :
    gPrimeLogRoundedRun 11776 256 (451211646754,451211663668)=(451215764035,451215781205) := by
  decide +kernel

theorem gPrimeLogBracket_12032 :
    GPrimeLogBracket 12032 (451215764035,451215781205) :=
  gPrimeLogBracket_step (n:=11776) (k:=256)
    (B:=(451211646754,451211663668)) (C:=(451215764035,451215781205))
    gPrimeLogBracket_11776 gPrimeLogRunCertificate_046

end TwinJacobsthal
