import TwinJacobsthal.Pass183RankinEulerProducts2
import TwinJacobsthal.Pass180EulerPage3

namespace TwinJacobsthal.Pass183
open Pass180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough15_1 :
    rankinEulerHead 4000 1 ≤ ((1284351922248:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284347107215) (next := 1284351922248) eulerPage15
    rankinEulerThrough14_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough15_2 :
    rankinEulerHead 4000 2 ≤ ((1787350514475:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787337109483) (next := 1787350514475) eulerPage15
    rankinEulerThrough14_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough16_1 :
    rankinEulerHead 4250 1 ≤ ((1284356778254:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284351922248) (next := 1284356778254) eulerPage16
    rankinEulerThrough15_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough16_2 :
    rankinEulerHead 4250 2 ≤ ((1787364033372:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787350514475) (next := 1787364033372) eulerPage16
    rankinEulerThrough15_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough17_1 :
    rankinEulerHead 4500 1 ≤ ((1284360547979:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284356778254) (next := 1284360547979) eulerPage17
    rankinEulerThrough16_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough17_2 :
    rankinEulerHead 4500 2 ≤ ((1787374528000:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787364033372) (next := 1787374528000) eulerPage17
    rankinEulerThrough16_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough18_1 :
    rankinEulerHead 4750 1 ≤ ((1284364041513:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284360547979) (next := 1284364041513) eulerPage18
    rankinEulerThrough17_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough18_2 :
    rankinEulerHead 4750 2 ≤ ((1787384253642:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787374528000) (next := 1787384253642) eulerPage18
    rankinEulerThrough17_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough19_1 :
    rankinEulerHead 5000 1 ≤ ((1284367277139:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284364041513) (next := 1284367277139) eulerPage19
    rankinEulerThrough18_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough19_2 :
    rankinEulerHead 5000 2 ≤ ((1787393261212:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787384253642) (next := 1787393261212) eulerPage19
    rankinEulerThrough18_2 (by decide +kernel)

end TwinJacobsthal.Pass183
