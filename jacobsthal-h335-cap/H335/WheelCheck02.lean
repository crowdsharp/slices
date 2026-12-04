import H335.WheelCheck01

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_lower_42 : Lower wheel 42 12 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_2 : Upper wheel 2 2 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_39 : Lower wheel 39 12 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_1118 : Upper wheel 1118 434 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_58 : Lower wheel 58 17 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_48 : Lower wheel 48 15 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_38 : Lower wheel 38 11 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_36 : Lower wheel 36 11 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_1066 : Upper wheel 1066 414 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_62 : Lower wheel 62 19 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_56 : Lower wheel 56 16 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_46 : Lower wheel 46 13 :=
  wheel_lower (by decide) (by decide +kernel)

end JacobsthalH335
