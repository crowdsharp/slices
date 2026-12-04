import H188.Wheel

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_lower_12492 : Lower wheel 12492 4788 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_544 : Upper wheel 544 214 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_431 : Upper wheel 431 170 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_23 : Lower wheel 23 5 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_19 : Lower wheel 19 3 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_15 : Lower wheel 15 2 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_13 : Lower wheel 13 2 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_187 : Upper wheel 187 76 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_159 : Upper wheel 159 66 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
