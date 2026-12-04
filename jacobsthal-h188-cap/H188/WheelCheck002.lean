import H188.WheelCheck001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_38 : Upper wheel 38 18 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_33 : Upper wheel 33 16 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_29 : Upper wheel 29 15 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_25 : Upper wheel 25 13 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_21 : Upper wheel 21 11 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_17 : Upper wheel 17 10 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_13 : Upper wheel 13 7 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
