import TwinJacobsthal.GSecondLogCertificate04

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_05 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      1280 256 (4186940234807,4186940358512)=(4194427294407,4194427418380) := by decide +kernel

theorem gSecondLogBracket_1536 :
    RationalSumBracket gPrimeSecondLogTerm 1536 (4194427294407,4194427418380) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=1280) (k:=256)
    (B:=(4186940234807,4186940358512)) (C:=(4194427294407,4194427418380))
    gSecondLogBracket_1280 gSecondLogRunCertificate_05

end TwinJacobsthal
