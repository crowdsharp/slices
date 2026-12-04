import H335.WheelCheck06

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_upper_282 : Upper wheel 282 113 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_14 : Lower wheel 14 2 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_275 : Upper wheel 275 111 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_265 : Upper wheel 265 107 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_13 : Lower wheel 13 2 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_257 : Upper wheel 257 104 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_254 : Upper wheel 254 103 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_240 : Upper wheel 240 97 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_238 : Upper wheel 238 96 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_233 : Upper wheel 233 94 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_231 : Upper wheel 231 93 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_218 : Upper wheel 218 88 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH335
