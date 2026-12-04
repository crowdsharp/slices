import H188.WheelCheck201

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_35 : Upper wheel 35 17 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_31 : Upper wheel 31 16 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_27 : Upper wheel 27 14 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_23 : Upper wheel 23 12 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_19 : Upper wheel 19 11 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_15 : Upper wheel 15 8 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
