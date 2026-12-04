import H612.Rules
import H612.WheelChecks


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_11 : Upper (oddPrimorial 4) 11 7 :=
  upper_base 11 7 wheel_upper_11

theorem upper_5_11 : Upper (oddPrimorial 5) 11 7 :=
  upper_step 4 11 11 7 0
    (by decide) prime_4 upper_4_11 (lower_trivial (oddPrimorial 4) 1)

theorem lower_4_11 : Lower (oddPrimorial 4) 11 3 :=
  lower_base 11 3 wheel_lower_11

theorem lower_5_11 : Lower (oddPrimorial 5) 11 2 :=
  lower_step 4 11 11 3 1
    (by decide) prime_4 lower_4_11 (upper_trivial (oddPrimorial 4) 1)

theorem lower_6_11 : Lower (oddPrimorial 6) 11 1 :=
  lower_step 5 13 11 2 1
    (by decide) prime_5 lower_5_11 (upper_trivial (oddPrimorial 5) 1)

theorem upper_4_4 : Upper (oddPrimorial 4) 4 3 :=
  upper_base 4 3 wheel_upper_4

end JacobsthalH612
