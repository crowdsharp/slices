import TwinJacobsthal.GPrimeLogCertificate035

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_036 :
    gPrimeLogRoundedRun 9216 256 (451165727673,451165742027)=(451172208937,451172223547) := by
  decide +kernel

theorem gPrimeLogBracket_9472 :
    GPrimeLogBracket 9472 (451172208937,451172223547) :=
  gPrimeLogBracket_step (n:=9216) (k:=256)
    (B:=(451165727673,451165742027)) (C:=(451172208937,451172223547))
    gPrimeLogBracket_9216 gPrimeLogRunCertificate_036

end TwinJacobsthal
