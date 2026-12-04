import TwinJacobsthal.Pass183RankinEulerProducts1
import TwinJacobsthal.Pass180EulerPage2

namespace TwinJacobsthal.Pass183
open Pass180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough10_1 :
    rankinEulerHead 2750 1 ≤ ((1284317151266:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284304583811) (next := 1284317151266) eulerPage10
    rankinEulerThrough9_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough10_2 :
    rankinEulerHead 2750 2 ≤ ((1787253709008:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787218718196) (next := 1787253709008) eulerPage10
    rankinEulerThrough9_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough11_1 :
    rankinEulerHead 3000 1 ≤ ((1284326212907:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284317151266) (next := 1284326212907) eulerPage11
    rankinEulerThrough10_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough11_2 :
    rankinEulerHead 3000 2 ≤ ((1787278938231:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787253709008) (next := 1787278938231) eulerPage11
    rankinEulerThrough10_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough12_1 :
    rankinEulerHead 3250 1 ≤ ((1284333363239:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284326212907) (next := 1284333363239) eulerPage12
    rankinEulerThrough11_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough12_2 :
    rankinEulerHead 3250 2 ≤ ((1787298845602:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787278938231) (next := 1787298845602) eulerPage12
    rankinEulerThrough11_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough13_1 :
    rankinEulerHead 3500 1 ≤ ((1284340627182:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284333363239) (next := 1284340627182) eulerPage13
    rankinEulerThrough12_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough13_2 :
    rankinEulerHead 3500 2 ≤ ((1787319068912:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787298845602) (next := 1787319068912) eulerPage13
    rankinEulerThrough12_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough14_1 :
    rankinEulerHead 3750 1 ≤ ((1284347107215:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284340627182) (next := 1284347107215) eulerPage14
    rankinEulerThrough13_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough14_2 :
    rankinEulerHead 3750 2 ≤ ((1787337109483:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1787319068912) (next := 1787337109483) eulerPage14
    rankinEulerThrough13_2 (by decide +kernel)

end TwinJacobsthal.Pass183
