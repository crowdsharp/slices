import TwinJacobsthal.GPrimeLogCertificate036

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_037 :
    gPrimeLogRoundedRun 9472 256 (451172208937,451172223547)=(451177384912,451177399778) := by
  decide +kernel

theorem gPrimeLogBracket_9728 :
    GPrimeLogBracket 9728 (451177384912,451177399778) :=
  gPrimeLogBracket_step (n:=9472) (k:=256)
    (B:=(451172208937,451172223547)) (C:=(451177384912,451177399778))
    gPrimeLogBracket_9472 gPrimeLogRunCertificate_037

end TwinJacobsthal
