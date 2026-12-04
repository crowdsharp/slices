import TwinJacobsthal.Pass183RankinEulerProducts3
import TwinJacobsthal.Pass180EulerPage4

namespace TwinJacobsthal.Pass183
open Pass180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough20_1 :
    rankinEulerHead 5250 1 ≤ ((1284370024443:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284367277139) (next := 1284370024443) eulerPage20
    rankinEulerThrough19_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough20_2 :
    rankinEulerHead 5250 2 ≤ ((1787400909300:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787393261212) (next := 1787400909300) eulerPage20
    rankinEulerThrough19_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough21_1 :
    rankinEulerHead 5500 1 ≤ ((1284372510069:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284370024443) (next := 1284372510069) eulerPage21
    rankinEulerThrough20_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough21_2 :
    rankinEulerHead 5500 2 ≤ ((1787407828863:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787400909300) (next := 1787407828863) eulerPage21
    rankinEulerThrough20_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough22_1 :
    rankinEulerHead 5750 1 ≤ ((1284375109113:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284372510069) (next := 1284375109113) eulerPage22
    rankinEulerThrough21_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough22_2 :
    rankinEulerHead 5750 2 ≤ ((1787415064120:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787407828863) (next := 1787415064120) eulerPage22
    rankinEulerThrough21_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough23_1 :
    rankinEulerHead 6000 1 ≤ ((1284377050967:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284375109113) (next := 1284377050967) eulerPage23
    rankinEulerThrough22_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough23_2 :
    rankinEulerHead 6000 2 ≤ ((1787420469850:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787415064120) (next := 1787420469850) eulerPage23
    rankinEulerThrough22_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough24_1 :
    rankinEulerHead 6250 1 ≤ ((1284379039120:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284377050967) (next := 1284379039120) eulerPage24
    rankinEulerThrough23_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough24_2 :
    rankinEulerHead 6250 2 ≤ ((1787426004438:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787420469850) (next := 1787426004438) eulerPage24
    rankinEulerThrough23_2 (by decide +kernel)

end TwinJacobsthal.Pass183
