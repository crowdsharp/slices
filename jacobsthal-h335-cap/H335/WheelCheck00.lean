import H335.Wheel

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_lower_786 : Lower wheel 786 297 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_2696 : Upper wheel 2696 1039 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_2413 : Upper wheel 2413 930 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_141 : Lower wheel 141 50 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_1993 : Upper wheel 1993 769 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_117 : Lower wheel 117 40 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_104 : Lower wheel 104 36 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_7 : Upper wheel 7 5 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_1581 : Upper wheel 1581 611 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_93 : Lower wheel 93 31 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_83 : Lower wheel 83 27 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_5 : Upper wheel 5 4 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH335
