import H188.Wheel

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_lower_38 : Lower wheel 38 11 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_2 : Upper wheel 2 2 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_403 : Upper wheel 403 159 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_338 : Upper wheel 338 135 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_291 : Upper wheel 291 117 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_236 : Upper wheel 236 96 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_205 : Upper wheel 205 83 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_172 : Upper wheel 172 71 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_129 : Upper wheel 129 54 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
