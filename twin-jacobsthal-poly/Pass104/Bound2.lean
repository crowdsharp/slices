import Pass104.Bridge
import Pass104.W2x40

namespace Subcubic.Pass104.Bound2
open Pass95 Pass96 Oppermann

def budget : ℚ := 1923219/1000000

theorem upper (hm : PartialMertensInput 100000 (7/25000)) {x : ℝ}
    (hx : 1≤x) (hi : inWindow 1 (X x)) :
    weightedDeletion 1 x ≤ 2*(budget:ℝ)*countScale x := by
  have hl : (10:ℝ)^40≤X x := hi.1
  have hu : X x≤(10:ℝ)^43 := hi.2
  have h := interval_deletion (lo := 40) (up := 43) (i := 1) W2x40.certified
    (by norm_num [W2x40.table,siftExponent]) (by norm_num [W2x40.table,kTwo,windowTerms])
    W2x40.mode W2x40.fits hm hx hi hl hu
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
  norm_num [W2x40.budget,budget]

end Subcubic.Pass104.Bound2
