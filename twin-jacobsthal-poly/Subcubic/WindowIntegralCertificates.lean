import Subcubic.WindowFirstCertificate01
import Subcubic.WindowFirstCertificate02
import Subcubic.WindowFirstCertificate03
import Subcubic.WindowFirstCertificate04
import Subcubic.WindowFirstCertificate05
import Subcubic.WindowFirstCertificate06
import Subcubic.WindowFirstCertificate07
import Subcubic.WindowFirstCertificate08
import Subcubic.WindowFirstCertificate09
import Subcubic.WindowFirstCertificate10

namespace Subcubic
noncomputable def tableFirstIntegralUpper (i : Fin 10) : ℝ :=
  match i.val with
  | 0 => 164534920/10^8
  | 1 => 175726617/10^8
  | 2 => 211394716/10^8
  | 3 => 212339152/10^8
  | 4 => 191085118/10^8
  | 5 => 163135136/10^8
  | 6 => 177547335/10^8
  | 7 => 217206512/10^8
  | 8 => 194262680/10^8
  | _ => 203117544/10^8

theorem tableFirstIntegralUpper_positive (i : Fin 10) : 0 < tableFirstIntegralUpper i := by
  fin_cases i <;> norm_num [tableFirstIntegralUpper]

theorem tableFirstIntegralUpper_sum (i : Fin 10) :
    windowFirstSum (tableWindow i) 180 ≤ tableFirstIntegralUpper i := by
  fin_cases i
  · simpa [tableFirstIntegralUpper] using window_first_certificate_01
  · simpa [tableFirstIntegralUpper] using window_first_certificate_02
  · simpa [tableFirstIntegralUpper] using window_first_certificate_03
  · simpa [tableFirstIntegralUpper] using window_first_certificate_04
  · simpa [tableFirstIntegralUpper] using window_first_certificate_05
  · simpa [tableFirstIntegralUpper] using window_first_certificate_06
  · simpa [tableFirstIntegralUpper] using window_first_certificate_07
  · simpa [tableFirstIntegralUpper] using window_first_certificate_08
  · simpa [tableFirstIntegralUpper] using window_first_certificate_09
  · simpa [tableFirstIntegralUpper] using window_first_certificate_10

theorem tableFirstIntegralUpper_valid (i : Fin 10) :
    (∫ b in (tableWindow i).b₀..(tableWindow i).b₃, windowFirstKernel (tableWindow i) b) <
      tableFirstIntegralUpper i :=
  (window_first_integral_upper (tableWindow_admissible i)).trans_le (tableFirstIntegralUpper_sum i)
end Subcubic
