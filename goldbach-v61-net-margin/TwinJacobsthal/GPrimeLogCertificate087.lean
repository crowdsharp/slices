import TwinJacobsthal.GPrimeLogCertificate086

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_087 :
    gPrimeLogRoundedRun 22272 256 (451292402324,451292429734)=(451293361853,451293389519) := by
  decide +kernel

theorem gPrimeLogBracket_22528 :
    GPrimeLogBracket 22528 (451293361853,451293389519) :=
  gPrimeLogBracket_step (n:=22272) (k:=256)
    (B:=(451292402324,451292429734)) (C:=(451293361853,451293389519))
    gPrimeLogBracket_22272 gPrimeLogRunCertificate_087

end TwinJacobsthal
