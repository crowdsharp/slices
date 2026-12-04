import H612.Rules
import H612.WheelChecks


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_9 : Upper (oddPrimorial 4) 9 6 :=
  upper_base 9 6 wheel_upper_9

theorem lower_4_9 : Lower (oddPrimorial 4) 9 2 :=
  lower_base 9 2 wheel_lower_9

theorem lower_5_9 : Lower (oddPrimorial 5) 9 1 :=
  lower_step 4 11 9 2 1
    (by decide) prime_4 lower_4_9 (upper_trivial (oddPrimorial 4) 1)

theorem upper_4_6 : Upper (oddPrimorial 4) 6 4 :=
  upper_base 6 4 wheel_upper_6

theorem lower_4_6 : Lower (oddPrimorial 4) 6 1 :=
  lower_base 6 1 wheel_lower_6

theorem upper_4_3 : Upper (oddPrimorial 4) 3 2 :=
  upper_base 3 2 wheel_upper_3

end JacobsthalH612
