import H188.WheelCheck101

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_36 : Upper wheel 36 18 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_32 : Upper wheel 32 16 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_28 : Upper wheel 28 14 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_24 : Upper wheel 24 12 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_20 : Upper wheel 20 11 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_16 : Upper wheel 16 9 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_12 : Upper wheel 12 7 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
