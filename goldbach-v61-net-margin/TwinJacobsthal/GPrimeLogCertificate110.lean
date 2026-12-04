import TwinJacobsthal.GPrimeLogCertificate109

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_110 :
    gPrimeLogRoundedRun 28160 256 (451311063473,451311096771)=(451311626909,451311660463) := by
  decide +kernel

theorem gPrimeLogBracket_28416 :
    GPrimeLogBracket 28416 (451311626909,451311660463) :=
  gPrimeLogBracket_step (n:=28160) (k:=256)
    (B:=(451311063473,451311096771)) (C:=(451311626909,451311660463))
    gPrimeLogBracket_28160 gPrimeLogRunCertificate_110

end TwinJacobsthal
