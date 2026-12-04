import TwinJacobsthal.Pass183RankinEulerProducts4
import TwinJacobsthal.Pass180EulerPage5

namespace TwinJacobsthal.Pass183
open Pass180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough25_1 :
    rankinEulerHead 6500 1 ≤ ((1284380945084:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284379039120) (next := 1284380945084) eulerPage25
    rankinEulerThrough24_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough25_2 :
    rankinEulerHead 6500 2 ≤ ((1787431310206:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787426004438) (next := 1787431310206) eulerPage25
    rankinEulerThrough24_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough26_1 :
    rankinEulerHead 6750 1 ≤ ((1284382523502:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284380945084) (next := 1284382523502) eulerPage26
    rankinEulerThrough25_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough26_2 :
    rankinEulerHead 6750 2 ≤ ((1787435704136:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787431310206) (next := 1787435704136) eulerPage26
    rankinEulerThrough25_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough27_1 :
    rankinEulerHead 7000 1 ≤ ((1284384206537:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284382523502) (next := 1284384206537) eulerPage27
    rankinEulerThrough26_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough27_2 :
    rankinEulerHead 7000 2 ≤ ((1787440389276:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787435704136) (next := 1787440389276) eulerPage27
    rankinEulerThrough26_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough28_1 :
    rankinEulerHead 7250 1 ≤ ((1284385570317:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284384206537) (next := 1284385570317) eulerPage28
    rankinEulerThrough27_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough28_2 :
    rankinEulerHead 7250 2 ≤ ((1787444185677:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787440389276) (next := 1787444185677) eulerPage28
    rankinEulerThrough27_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough29_1 :
    rankinEulerHead 7500 1 ≤ ((1284386652957:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284385570317) (next := 1284386652957) eulerPage29
    rankinEulerThrough28_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough29_2 :
    rankinEulerHead 7500 2 ≤ ((1787447199447:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787444185677) (next := 1787447199447) eulerPage29
    rankinEulerThrough28_2 (by decide +kernel)

end TwinJacobsthal.Pass183
