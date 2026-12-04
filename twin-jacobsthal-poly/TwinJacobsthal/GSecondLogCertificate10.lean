import TwinJacobsthal.GSecondLogCertificate09

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_10 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      2560 256 (4210060319665,4210060445282)=(4212395708896,4212395834773) := by decide +kernel

theorem gSecondLogBracket_2816 :
    RationalSumBracket gPrimeSecondLogTerm 2816 (4212395708896,4212395834773) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=2560) (k:=256)
    (B:=(4210060319665,4210060445282)) (C:=(4212395708896,4212395834773))
    gSecondLogBracket_2560 gSecondLogRunCertificate_10

end TwinJacobsthal
