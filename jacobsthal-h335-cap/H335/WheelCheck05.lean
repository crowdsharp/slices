import H335.WheelCheck04

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_upper_515 : Upper wheel 515 203 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_22 : Lower wheel 22 5 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_473 : Upper wheel 473 186 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_454 : Upper wheel 454 179 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_26 : Lower wheel 26 6 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_23 : Lower wheel 23 5 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_445 : Upper wheel 445 175 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_429 : Upper wheel 429 168 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_421 : Upper wheel 421 165 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_406 : Upper wheel 406 160 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_21 : Lower wheel 21 5 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_17 : Lower wheel 17 3 :=
  wheel_lower (by decide) (by decide +kernel)

end JacobsthalH335
