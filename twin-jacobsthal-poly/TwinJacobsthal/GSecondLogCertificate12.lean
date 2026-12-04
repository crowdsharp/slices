import TwinJacobsthal.GSecondLogCertificate11

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_12 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      3072 256 (4214166998174,4214167124309)=(4215638756493,4215638882886) := by decide +kernel

theorem gSecondLogBracket_3328 :
    RationalSumBracket gPrimeSecondLogTerm 3328 (4215638756493,4215638882886) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=3072) (k:=256)
    (B:=(4214166998174,4214167124309)) (C:=(4215638756493,4215638882886))
    gSecondLogBracket_3072 gSecondLogRunCertificate_12

end TwinJacobsthal
