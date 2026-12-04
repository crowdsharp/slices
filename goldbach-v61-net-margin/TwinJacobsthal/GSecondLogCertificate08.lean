import TwinJacobsthal.GSecondLogCertificate07

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_08 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      2048 256 (4204028090344,4204028214837)=(4207332502597,4207332627932) := by decide +kernel

theorem gSecondLogBracket_2304 :
    RationalSumBracket gPrimeSecondLogTerm 2304 (4207332502597,4207332627932) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=2048) (k:=256)
    (B:=(4204028090344,4204028214837)) (C:=(4207332502597,4207332627932))
    gSecondLogBracket_2048 gSecondLogRunCertificate_08

end TwinJacobsthal
