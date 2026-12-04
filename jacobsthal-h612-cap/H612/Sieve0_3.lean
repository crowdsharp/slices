import H612.Rules
import H612.WheelChecks


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_7 : Upper (oddPrimorial 4) 7 5 :=
  upper_base 7 5 wheel_upper_7

theorem lower_4_7 : Lower (oddPrimorial 4) 7 2 :=
  lower_base 7 2 wheel_lower_7

theorem lower_5_7 : Lower (oddPrimorial 5) 7 1 :=
  lower_step 4 11 7 2 1
    (by decide) prime_4 lower_4_7 (upper_trivial (oddPrimorial 4) 1)

theorem upper_4_5 : Upper (oddPrimorial 4) 5 4 :=
  upper_base 5 4 wheel_upper_5

theorem lower_4_5 : Lower (oddPrimorial 4) 5 1 :=
  lower_base 5 1 wheel_lower_5

theorem upper_4_2 : Upper (oddPrimorial 4) 2 2 :=
  upper_base 2 2 wheel_upper_2

end JacobsthalH612
