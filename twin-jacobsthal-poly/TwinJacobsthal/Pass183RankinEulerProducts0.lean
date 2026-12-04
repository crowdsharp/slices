import TwinJacobsthal.Pass183RankinEulerHead
import TwinJacobsthal.Pass180EulerPage0

namespace TwinJacobsthal.Pass183
open Pass180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough0_1 :
    rankinEulerHead 250 1 ≤ ((1282839310659:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1000000000000) (next := 1282839310659) eulerPage0
    (by norm_num [rankinEulerHead]) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough0_2 :
    rankinEulerHead 250 2 ≤ ((1783133530164:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1000000000000) (next := 1783133530164) eulerPage0
    (by norm_num [rankinEulerHead]) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough1_1 :
    rankinEulerHead 500 1 ≤ ((1283718291789:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1282839310659) (next := 1283718291789) eulerPage1
    rankinEulerThrough0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough1_2 :
    rankinEulerHead 500 2 ≤ ((1785585356417:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1783133530164) (next := 1785585356417) eulerPage1
    rankinEulerThrough0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough2_1 :
    rankinEulerHead 750 1 ≤ ((1283970848494:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1283718291789) (next := 1283970848494) eulerPage2
    rankinEulerThrough1_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough2_2 :
    rankinEulerHead 750 2 ≤ ((1786289179072:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1785585356417) (next := 1786289179072) eulerPage2
    rankinEulerThrough1_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough3_1 :
    rankinEulerHead 1000 1 ≤ ((1284094932111:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1283970848494) (next := 1284094932111) eulerPage3
    rankinEulerThrough2_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough3_2 :
    rankinEulerHead 1000 2 ≤ ((1786634855932:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1786289179072) (next := 1786634855932) eulerPage3
    rankinEulerThrough2_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough4_1 :
    rankinEulerHead 1250 1 ≤ ((1284169424000:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1284094932111) (next := 1284169424000) eulerPage4
    rankinEulerThrough3_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankinEulerThrough4_2 :
    rankinEulerHead 1250 2 ≤ ((1786842338895:ℚ)/10^12:ℚ) :=
  rankin_euler_cert_extend (prior := 1786634855932) (next := 1786842338895) eulerPage4
    rankinEulerThrough3_2 (by decide +kernel)

end TwinJacobsthal.Pass183
