import H188.WheelCheck300

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_115 : Upper wheel 115 50 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_92 : Upper wheel 92 40 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_80 : Upper wheel 80 35 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_70 : Upper wheel 70 30 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_63 : Upper wheel 63 28 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_55 : Upper wheel 55 25 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_50 : Upper wheel 50 24 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_46 : Upper wheel 46 22 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_40 : Upper wheel 40 19 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
