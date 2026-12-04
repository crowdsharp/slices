import TwinJacobsthal.GPrimeLogCertificate032

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_033 :
    gPrimeLogRoundedRun 8448 256 (451145927759,451145941344)=(451152551347,451152565188) := by
  decide +kernel

theorem gPrimeLogBracket_8704 :
    GPrimeLogBracket 8704 (451152551347,451152565188) :=
  gPrimeLogBracket_step (n:=8448) (k:=256)
    (B:=(451145927759,451145941344)) (C:=(451152551347,451152565188))
    gPrimeLogBracket_8448 gPrimeLogRunCertificate_033

end TwinJacobsthal
