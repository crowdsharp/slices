import TwinJacobsthal.GPrimeLogCertificate047

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_048 :
    gPrimeLogRoundedRun 12288 256 (451219454097,451219471523)=(451222994432,451223012114) := by
  decide +kernel

theorem gPrimeLogBracket_12544 :
    GPrimeLogBracket 12544 (451222994432,451223012114) :=
  gPrimeLogBracket_step (n:=12288) (k:=256)
    (B:=(451219454097,451219471523)) (C:=(451222994432,451223012114))
    gPrimeLogBracket_12288 gPrimeLogRunCertificate_048

end TwinJacobsthal
