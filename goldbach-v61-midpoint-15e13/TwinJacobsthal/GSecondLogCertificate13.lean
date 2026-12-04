import TwinJacobsthal.GSecondLogCertificate12

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_13 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      3328 256 (4215638756493,4215638882886)=(4217148498110,4217148624762) := by decide +kernel

theorem gSecondLogBracket_3584 :
    RationalSumBracket gPrimeSecondLogTerm 3584 (4217148498110,4217148624762) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=3328) (k:=256)
    (B:=(4215638756493,4215638882886)) (C:=(4217148498110,4217148624762))
    gSecondLogBracket_3328 gSecondLogRunCertificate_13

end TwinJacobsthal
