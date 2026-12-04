import TwinJacobsthal.GSecondLogCertificate03

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_04 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      1024 256 (4176271662796,4176271784975)=(4186940234807,4186940358512) := by decide +kernel

theorem gSecondLogBracket_1280 :
    RationalSumBracket gPrimeSecondLogTerm 1280 (4186940234807,4186940358512) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=1024) (k:=256)
    (B:=(4176271662796,4176271784975)) (C:=(4186940234807,4186940358512))
    gSecondLogBracket_1024 gSecondLogRunCertificate_04

end TwinJacobsthal
