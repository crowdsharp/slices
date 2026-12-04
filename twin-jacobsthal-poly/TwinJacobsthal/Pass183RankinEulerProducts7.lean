import TwinJacobsthal.Pass183RankinEulerProducts6
import TwinJacobsthal.Pass180EulerPage7

namespace TwinJacobsthal.Pass183
open Pass180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough35_1 :
    rankinEulerHead 9000 1 ≤ ((1284393030741:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284392181585) (next := 1284393030741) eulerPage35
    rankinEulerThrough34_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough35_2 :
    rankinEulerHead 9000 2 ≤ ((1787464953252:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787462589478) (next := 1787464953252) eulerPage35
    rankinEulerThrough34_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough36_1 :
    rankinEulerHead 9250 1 ≤ ((1284393926171:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284393030741) (next := 1284393926171) eulerPage36
    rankinEulerThrough35_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough36_2 :
    rankinEulerHead 9250 2 ≤ ((1787467445831:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787464953252) (next := 1787467445831) eulerPage36
    rankinEulerThrough35_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough37_1 :
    rankinEulerHead 9500 1 ≤ ((1284394830365:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284393926171) (next := 1284394830365) eulerPage37
    rankinEulerThrough36_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough37_2 :
    rankinEulerHead 9500 2 ≤ ((1787469962798:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787467445831) (next := 1787469962798) eulerPage37
    rankinEulerThrough36_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough38_1 :
    rankinEulerHead 9750 1 ≤ ((1284395549545:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284394830365) (next := 1284395549545) eulerPage38
    rankinEulerThrough37_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough38_2 :
    rankinEulerHead 9750 2 ≤ ((1787471964746:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787469962798) (next := 1787471964746) eulerPage38
    rankinEulerThrough37_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough39_1 :
    rankinEulerHead 10000 1 ≤ ((1284396236239:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284395549545) (next := 1284396236239) eulerPage39
    rankinEulerThrough38_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough39_2 :
    rankinEulerHead 10000 2 ≤ ((1787473876261:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787471964746) (next := 1787473876261) eulerPage39
    rankinEulerThrough38_2 (by decide +kernel)

end TwinJacobsthal.Pass183
