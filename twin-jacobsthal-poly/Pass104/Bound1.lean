import Pass104.Bridge
import Pass104.W1x38

namespace Subcubic.Pass104.Bound1
open Pass95 Pass96 Oppermann

def budget : ℚ := 1877791/1000000

theorem upper (hm : PartialMertensInput 100000 (7/25000)) {x : ℝ}
    (hx : 1≤x) (hi : inWindow 0 (X x)) :
    weightedDeletion 0 x ≤ 2*(budget:ℝ)*countScale x := by
  have hl : (10:ℝ)^38≤X x := le_trans (by norm_num [windowStart]) hi.1
  have hu : X x≤(10:ℝ)^40 := hi.2
  have h := interval_deletion (lo := 38) (up := 40) (i := 0) W1x38.certified
    (by norm_num [W1x38.table,siftExponent]) (by norm_num [W1x38.table,kTwo,windowTerms])
    W1x38.mode W1x38.fits hm hx hi hl hu
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
  norm_num [W1x38.budget,budget]

end Subcubic.Pass104.Bound1
