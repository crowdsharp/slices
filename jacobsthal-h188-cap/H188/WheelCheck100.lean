import H188.Wheel

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_735 : Upper wheel 735 287 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_32 : Lower wheel 32 9 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_25 : Lower wheel 25 6 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_21 : Lower wheel 21 5 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_305 : Upper wheel 305 123 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_266 : Upper wheel 266 107 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_212 : Upper wheel 212 85 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_11 : Lower wheel 11 1 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_151 : Upper wheel 151 63 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
