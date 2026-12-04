import H335.WheelCheck03

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_lower_44 : Lower wheel 44 12 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_32 : Lower wheel 32 9 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_685 : Upper wheel 685 268 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_646 : Upper wheel 646 253 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_28 : Lower wheel 28 7 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_628 : Upper wheel 628 246 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_27 : Lower wheel 27 7 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_581 : Upper wheel 581 228 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_30 : Lower wheel 30 8 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_25 : Lower wheel 25 6 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_553 : Upper wheel 553 217 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_24 : Lower wheel 24 5 :=
  wheel_lower (by decide) (by decide +kernel)

end JacobsthalH335
