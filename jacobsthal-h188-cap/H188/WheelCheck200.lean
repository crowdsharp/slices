import H188.Wheel

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_658 : Upper wheel 658 257 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_28 : Lower wheel 28 7 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_22 : Lower wheel 22 5 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_17 : Lower wheel 17 3 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_16 : Lower wheel 16 2 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_14 : Lower wheel 14 2 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_12 : Lower wheel 12 1 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_176 : Upper wheel 176 72 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_141 : Upper wheel 141 59 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
