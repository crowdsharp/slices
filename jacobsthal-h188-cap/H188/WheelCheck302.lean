import H188.WheelCheck301

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_34 : Upper wheel 34 17 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_30 : Upper wheel 30 15 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_26 : Upper wheel 26 14 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_22 : Upper wheel 22 12 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_18 : Upper wheel 18 10 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_14 : Upper wheel 14 8 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
