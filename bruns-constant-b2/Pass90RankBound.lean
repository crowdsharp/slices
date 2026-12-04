import Pass86Finite

namespace TwinBrunSieve.Certificate90
open Certificate74 Certificate83 Certificate86

theorem shift_for_later_wheels {m : ℝ} (hm : 10^40 ≤ m) (hl : 250 ≤ Real.log m) :
    (973/100:ℝ) ≤ printedShift m := by
  have h := sharp_shift_lower (m:=m) (l:=250) (b:=10^8) (d:=10^8)
    (by linarith) (by norm_num) hl (by norm_num) (by norm_num)
    (by norm_num at hm ⊢; linarith) (by norm_num at hm ⊢; linarith)
  exact le_trans (by norm_num) h

end TwinBrunSieve.Certificate90
