import Pass104.Bridge
import Pass104.W4x48
import Pass104.W4x52
import Pass104.W4x54

namespace Subcubic.Pass104.Bound4
open Pass95 Pass96 Oppermann

def budget : ℚ := 1043743/500000

theorem upper (hm : PartialMertensInput 100000 (7/25000)) {x : ℝ}
    (hx : 1≤x) (hi : inWindow 3 (X x)) :
    weightedDeletion 3 x ≤ 2*(budget:ℝ)*countScale x := by
  have hl : (10:ℝ)^48≤X x := hi.1
  have hu : X x≤(10:ℝ)^57 := hi.2
  by_cases h52 : X x≤(10:ℝ)^52
  · have h := interval_deletion (lo := 48) (up := 52) (i := 3) W4x48.certified
      (by norm_num [W4x48.table,Packed.table,siftExponent]) (by norm_num [W4x48.table,Packed.table,kTwo,windowTerms])
      W4x48.mode W4x48.fits hm hx hi hl h52
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
    norm_num [W4x48.budget,budget]
  by_cases h54 : X x≤(10:ℝ)^54
  · have h := interval_deletion (lo := 52) (up := 54) (i := 3) W4x52.certified
      (by norm_num [W4x52.table,Packed.table,siftExponent]) (by norm_num [W4x52.table,Packed.table,kTwo,windowTerms])
      W4x52.mode W4x52.fits hm hx hi (le_of_not_ge h52) h54
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
    norm_num [W4x52.budget,budget]
  have h := interval_deletion (lo := 54) (up := 57) (i := 3) W4x54.certified
    (by norm_num [W4x54.table,Packed.table,siftExponent]) (by norm_num [W4x54.table,Packed.table,kTwo,windowTerms])
    W4x54.mode W4x54.fits hm hx hi (le_of_not_ge h54) hu
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
  norm_num [W4x54.budget,budget]

end Subcubic.Pass104.Bound4
