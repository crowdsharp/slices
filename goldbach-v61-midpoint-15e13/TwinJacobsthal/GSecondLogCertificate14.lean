import TwinJacobsthal.GSecondLogCertificate13

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_14 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      3584 256 (4217148498110,4217148624762)=(4218327489293,4218327616202) := by decide +kernel

theorem gSecondLogBracket_3840 :
    RationalSumBracket gPrimeSecondLogTerm 3840 (4218327489293,4218327616202) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=3584) (k:=256)
    (B:=(4217148498110,4217148624762)) (C:=(4218327489293,4218327616202))
    gSecondLogBracket_3584 gSecondLogRunCertificate_14

end TwinJacobsthal
