import H335.WheelCheck00

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_lower_68 : Lower wheel 68 22 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_4 : Upper wheel 4 3 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_1479 : Upper wheel 1479 572 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_87 : Lower wheel 87 28 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_77 : Lower wheel 77 26 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_64 : Lower wheel 64 20 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_51 : Lower wheel 51 15 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_3 : Upper wheel 3 2 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_1239 : Upper wheel 1239 480 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_72 : Lower wheel 72 23 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_65 : Lower wheel 65 20 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_53 : Lower wheel 53 16 :=
  wheel_lower (by decide) (by decide +kernel)

end JacobsthalH335
