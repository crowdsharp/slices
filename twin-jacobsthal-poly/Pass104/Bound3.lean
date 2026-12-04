import Pass104.Bridge
import Pass104.W3x43

namespace Subcubic.Pass104.Bound3
open Pass95 Pass96 Oppermann

def budget : ℚ := 402229/200000

theorem upper (hm : PartialMertensInput 100000 (7/25000)) {x : ℝ}
    (hx : 1≤x) (hi : inWindow 2 (X x)) :
    weightedDeletion 2 x ≤ 2*(budget:ℝ)*countScale x := by
  have hl : (10:ℝ)^43≤X x := hi.1
  have hu : X x≤(10:ℝ)^48 := hi.2
  have h := interval_deletion (lo := 43) (up := 48) (i := 2) W3x43.certified
    (by norm_num [W3x43.table,Packed.table,siftExponent]) (by norm_num [W3x43.table,Packed.table,kTwo,windowTerms])
    W3x43.mode W3x43.fits hm hx hi hl hu
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
  norm_num [W3x43.budget,budget]

end Subcubic.Pass104.Bound3
