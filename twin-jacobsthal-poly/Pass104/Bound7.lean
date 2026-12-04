import Pass104.Bridge
import Pass104.W7x260

namespace Subcubic.Pass104.Bound7
open Pass95 Pass96 Oppermann

def budget : ℚ := 2261781/1000000

theorem upper (hm : PartialMertensInput 100000 (7/25000)) {x : ℝ}
    (hx : 1≤x) (hi : inWindow 6 (X x)) :
    weightedDeletion 6 x ≤ 2*(budget:ℝ)*countScale x := by
  have hl : (10:ℝ)^260≤X x := hi.1
  have hu : X x≤(10:ℝ)^750 := hi.2
  have h := interval_deletion (lo := 260) (up := 750) (i := 6) W7x260.certified
    (by norm_num [W7x260.table,Packed.table,siftExponent]) (by norm_num [W7x260.table,Packed.table,kTwo,windowTerms])
    W7x260.mode W7x260.fits hm hx hi hl hu
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
  norm_num [W7x260.budget,budget]

end Subcubic.Pass104.Bound7
