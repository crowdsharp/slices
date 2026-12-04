import TwinJacobsthal.GPrimeLogCertificate025

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_026 :
    gPrimeLogRoundedRun 6656 256 (451082277555,451082289348)=(451094557549,451094569598) := by
  decide +kernel

theorem gPrimeLogBracket_6912 :
    GPrimeLogBracket 6912 (451094557549,451094569598) :=
  gPrimeLogBracket_step (n:=6656) (k:=256)
    (B:=(451082277555,451082289348)) (C:=(451094557549,451094569598))
    gPrimeLogBracket_6656 gPrimeLogRunCertificate_026

end TwinJacobsthal
