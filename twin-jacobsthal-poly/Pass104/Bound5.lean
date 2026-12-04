import Pass104.Bridge
import Pass104.W5x57
import Pass104.W5x76
import Pass104.W5x92
import Pass104.W5x102

namespace Subcubic.Pass104.Bound5
open Pass95 Pass96 Oppermann

def budget : ℚ := 274217/125000

theorem upper (hm : PartialMertensInput 100000 (7/25000)) {x : ℝ}
    (hx : 1≤x) (hi : inWindow 4 (X x)) :
    weightedDeletion 4 x ≤ 2*(budget:ℝ)*countScale x := by
  have hl : (10:ℝ)^57≤X x := hi.1
  have hu : X x≤(10:ℝ)^110 := hi.2
  by_cases h76 : X x≤(10:ℝ)^76
  · have h := interval_deletion (lo := 57) (up := 76) (i := 4) W5x57.certified
      (by norm_num [W5x57.table,Packed.table,siftExponent]) (by norm_num [W5x57.table,Packed.table,kTwo,windowTerms])
      W5x57.mode W5x57.fits hm hx hi hl h76
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
    norm_num [W5x57.budget,budget]
  by_cases h92 : X x≤(10:ℝ)^92
  · have h := interval_deletion (lo := 76) (up := 92) (i := 4) W5x76.certified
      (by norm_num [W5x76.table,Packed.table,siftExponent]) (by norm_num [W5x76.table,Packed.table,kTwo,windowTerms])
      W5x76.mode W5x76.fits hm hx hi (le_of_not_ge h76) h92
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
    norm_num [W5x76.budget,budget]
  by_cases h102 : X x≤(10:ℝ)^102
  · have h := interval_deletion (lo := 92) (up := 102) (i := 4) W5x92.certified
      (by norm_num [W5x92.table,Packed.table,siftExponent]) (by norm_num [W5x92.table,Packed.table,kTwo,windowTerms])
      W5x92.mode W5x92.fits hm hx hi (le_of_not_ge h92) h102
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
    norm_num [W5x92.budget,budget]
  have h := interval_deletion (lo := 102) (up := 110) (i := 4) W5x102.certified
    (by norm_num [W5x102.table,Packed.table,siftExponent]) (by norm_num [W5x102.table,Packed.table,kTwo,windowTerms])
    W5x102.mode W5x102.fits hm hx hi (le_of_not_ge h102) hu
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos hx (window_start_le hi)).le
  norm_num [W5x102.budget,budget]

end Subcubic.Pass104.Bound5
