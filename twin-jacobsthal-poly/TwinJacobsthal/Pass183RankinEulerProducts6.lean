import TwinJacobsthal.Pass183RankinEulerProducts5
import TwinJacobsthal.Pass180EulerPage6

namespace TwinJacobsthal.Pass183
open Pass180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough30_1 :
    rankinEulerHead 7750 1 ≤ ((1284388070351:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284386652957) (next := 1284388070351) eulerPage30
    rankinEulerThrough29_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough30_2 :
    rankinEulerHead 7750 2 ≤ ((1787451145067:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787447199447) (next := 1787451145067) eulerPage30
    rankinEulerThrough29_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough31_1 :
    rankinEulerHead 8000 1 ≤ ((1284389107451:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284388070351) (next := 1284389107451) eulerPage31
    rankinEulerThrough30_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough31_2 :
    rankinEulerHead 8000 2 ≤ ((1787454032048:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787451145067) (next := 1787454032048) eulerPage31
    rankinEulerThrough30_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough32_1 :
    rankinEulerHead 8250 1 ≤ ((1284390195906:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284389107451) (next := 1284390195906) eulerPage32
    rankinEulerThrough31_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough32_2 :
    rankinEulerHead 8250 2 ≤ ((1787457061975:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787454032048) (next := 1787457061975) eulerPage32
    rankinEulerThrough31_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough33_1 :
    rankinEulerHead 8500 1 ≤ ((1284391077976:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284390195906) (next := 1284391077976) eulerPage33
    rankinEulerThrough32_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough33_2 :
    rankinEulerHead 8500 2 ≤ ((1787459517383:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787457061975) (next := 1787459517383) eulerPage33
    rankinEulerThrough32_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough34_1 :
    rankinEulerHead 8750 1 ≤ ((1284392181585:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284391077976) (next := 1284392181585) eulerPage34
    rankinEulerThrough33_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough34_2 :
    rankinEulerHead 8750 2 ≤ ((1787462589478:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787459517383) (next := 1787462589478) eulerPage34
    rankinEulerThrough33_2 (by decide +kernel)

end TwinJacobsthal.Pass183
