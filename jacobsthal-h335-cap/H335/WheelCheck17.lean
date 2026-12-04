import H335.WheelCheck16

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_upper_27 : Upper wheel 27 14 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_26 : Upper wheel 26 14 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_25 : Upper wheel 25 13 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_24 : Upper wheel 24 12 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_23 : Upper wheel 23 12 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_22 : Upper wheel 22 12 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_21 : Upper wheel 21 11 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH335
