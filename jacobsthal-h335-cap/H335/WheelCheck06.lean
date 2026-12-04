import H335.WheelCheck05

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_upper_361 : Upper wheel 361 144 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_19 : Lower wheel 19 3 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_350 : Upper wheel 350 139 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_20 : Lower wheel 20 4 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_lower_18 : Lower wheel 18 3 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_335 : Upper wheel 335 134 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_330 : Upper wheel 330 131 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_308 : Upper wheel 308 123 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_16 : Lower wheel 16 2 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_304 : Upper wheel 304 122 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_292 : Upper wheel 292 117 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_15 : Lower wheel 15 2 :=
  wheel_lower (by decide) (by decide +kernel)

end JacobsthalH335
