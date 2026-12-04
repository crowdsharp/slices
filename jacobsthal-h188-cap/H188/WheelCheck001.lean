import H188.WheelCheck000

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH188
open JacobsthalFormal

theorem wheel_upper_124 : Upper wheel 124 53 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_111 : Upper wheel 111 48 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_90 : Upper wheel 90 38 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_77 : Upper wheel 77 33 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_66 : Upper wheel 66 29 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_60 : Upper wheel 60 26 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_54 : Upper wheel 54 24 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_49 : Upper wheel 49 24 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_45 : Upper wheel 45 21 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH188
