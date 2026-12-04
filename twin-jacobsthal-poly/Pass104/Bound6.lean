import Pass104.Bridge
import Pass104.W6x110
import Pass104.W6x185

namespace Subcubic.Pass104.Bound6
open Pass95 Pass96 Oppermann

def budget : ℚ := 2246891/1000000

theorem upper (hm : PartialMertensInput 100000 (7/25000)) {x : ℝ}
    (hx : 1≤x) (hi : inWindow 5 (X x)) :
    weightedDeletion 5 x ≤ 2*(budget:ℝ)*countScale x := by
  have hl : (10:ℝ)^110≤X x := hi.1
  have hu : X x≤(10:ℝ)^260 := hi.2
  by_cases h185 : X x≤(10:ℝ)^185
  · have h := interval_deletion (lo := 110) (up := 185) (i := 5) W6x110.certified
      (by norm_num [W6x110.table,Packed.table,siftExponent]) (by norm_num [W6x110.table,Packed.table,kTwo,windowTerms])
      W6x110.mode W6x110.fits hm hx hi hl h185
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
    norm_num [W6x110.budget,budget]
  have h := interval_deletion (lo := 185) (up := 260) (i := 5) W6x185.certified
    (by norm_num [W6x185.table,Packed.table,siftExponent]) (by norm_num [W6x185.table,Packed.table,kTwo,windowTerms])
    W6x185.mode W6x185.fits hm hx hi (le_of_not_ge h185) hu
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
  norm_num [W6x185.budget,budget]

end Subcubic.Pass104.Bound6
