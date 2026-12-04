import TwinJacobsthal.GSecondLogCertificate08

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_09 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      2304 256 (4207332502597,4207332627932)=(4210060319665,4210060445282) := by decide +kernel

theorem gSecondLogBracket_2560 :
    RationalSumBracket gPrimeSecondLogTerm 2560 (4210060319665,4210060445282) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=2304) (k:=256)
    (B:=(4207332502597,4207332627932)) (C:=(4210060319665,4210060445282))
    gSecondLogBracket_2304 gSecondLogRunCertificate_09

end TwinJacobsthal
