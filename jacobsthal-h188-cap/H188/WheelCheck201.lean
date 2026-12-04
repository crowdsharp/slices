import H188.WheelCheck200

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_117 : Upper wheel 117 50 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_96 : Upper wheel 96 42 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_83 : Upper wheel 83 36 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_73 : Upper wheel 73 31 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_64 : Upper wheel 64 28 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_56 : Upper wheel 56 25 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_52 : Upper wheel 52 24 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_47 : Upper wheel 47 23 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_41 : Upper wheel 41 20 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
