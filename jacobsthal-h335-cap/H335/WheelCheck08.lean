import H335.Wheel

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace JacobsthalH335
open JacobsthalFormal

theorem wheel_lower_12 : Lower wheel 12 1 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_206 : Upper wheel 206 83 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_202 : Upper wheel 202 82 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_lower_11 : Lower wheel 11 1 :=
  wheel_lower (by decide) (by decide +kernel)

theorem wheel_upper_201 : Upper wheel 201 82 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_197 : Upper wheel 197 80 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_192 : Upper wheel 192 78 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_191 : Upper wheel 191 78 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_183 : Upper wheel 183 74 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_179 : Upper wheel 179 73 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_175 : Upper wheel 175 72 :=
  wheel_upper (by decide) (by decide +kernel)

theorem wheel_upper_171 : Upper wheel 171 71 :=
  wheel_upper (by decide) (by decide +kernel)

end JacobsthalH335
