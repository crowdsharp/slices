import TwinJacobsthal.Pass183RankinEulerProducts0
import TwinJacobsthal.Pass180EulerPage1

namespace TwinJacobsthal.Pass183
open Pass180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough5_1 :
    rankinEulerHead 1500 1 ≤ ((1284216737911:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284169424000) (next := 1284216737911) eulerPage5
    rankinEulerThrough4_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough5_2 :
    rankinEulerHead 1500 2 ≤ ((1786974106067:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1786842338895) (next := 1786974106067) eulerPage5
    rankinEulerThrough4_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough6_1 :
    rankinEulerHead 1750 1 ≤ ((1284248931981:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284216737911) (next := 1284248931981) eulerPage6
    rankinEulerThrough5_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough6_2 :
    rankinEulerHead 1750 2 ≤ ((1787063757975:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1786974106067) (next := 1787063757975) eulerPage6
    rankinEulerThrough5_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough7_1 :
    rankinEulerHead 2000 1 ≤ ((1284271583903:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284248931981) (next := 1284271583903) eulerPage7
    rankinEulerThrough6_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough7_2 :
    rankinEulerHead 2000 2 ≤ ((1787126833643:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787063757975) (next := 1787126833643) eulerPage7
    rankinEulerThrough6_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough8_1 :
    rankinEulerHead 2250 1 ≤ ((1284289382857:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284271583903) (next := 1284289382857) eulerPage8
    rankinEulerThrough7_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough8_2 :
    rankinEulerHead 2250 2 ≤ ((1787176393679:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787126833643) (next := 1787176393679) eulerPage8
    rankinEulerThrough7_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough9_1 :
    rankinEulerHead 2500 1 ≤ ((1284304583811:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284289382857) (next := 1284304583811) eulerPage9
    rankinEulerThrough8_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough9_2 :
    rankinEulerHead 2500 2 ≤ ((1787218718196:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787176393679) (next := 1787218718196) eulerPage9
    rankinEulerThrough8_2 (by decide +kernel)

end TwinJacobsthal.Pass183
