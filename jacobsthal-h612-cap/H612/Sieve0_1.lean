import H612.Rules
import H612.WheelChecks


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_10 : Upper (oddPrimorial 4) 10 6 :=
  upper_base 10 6 wheel_upper_10

theorem lower_4_10 : Lower (oddPrimorial 4) 10 2 :=
  lower_base 10 2 wheel_lower_10

theorem lower_5_10 : Lower (oddPrimorial 5) 10 1 :=
  lower_step 4 11 10 2 1
    (by decide) prime_4 lower_4_10 (upper_trivial (oddPrimorial 4) 1)

theorem upper_4_8 : Upper (oddPrimorial 4) 8 5 :=
  upper_base 8 5 wheel_upper_8

theorem lower_4_8 : Lower (oddPrimorial 4) 8 2 :=
  lower_base 8 2 wheel_lower_8

theorem lower_5_8 : Lower (oddPrimorial 5) 8 1 :=
  lower_step 4 11 8 2 1
    (by decide) prime_4 lower_4_8 (upper_trivial (oddPrimorial 4) 1)

end JacobsthalH612
