import Pass100.Segment
import Pass99.W3

namespace Subcubic.Pass100.W3
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params43 (r : Fin 37) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(46,7), (45,6), (45,6), (45,6), (44,6), (44,5), (44,5), (43,5), (43,5), (43,5), (42,5), (42,4), (42,4), (41,4), (41,4), (41,4), (40,4), (40,4), (40,4), (39,3), (39,3), (39,3), (38,3), (38,3), (38,3), (37,3), (37,2), (37,2), (36,2), (36,2), (36,2), (35,2), (35,2), (35,2), (34,2), (34,2), (34,1)]
  entries[r.val]?.getD (0,0)

private theorem fits43 : ∀ r : Fin 37,
    Fits Pass99.W3.table (428+r.val) (params43 r).1
      (43*23025/10000) (46*23026/10000) (family (params43 r).2) := by
  decide +kernel

private def params46 (r : Fin 37) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(49,7), (48,7), (48,7), (48,6), (47,6), (47,6), (47,6), (46,6), (46,5), (46,5), (45,5), (45,5), (45,5), (44,5), (44,4), (43,4), (43,4), (43,4), (42,4), (42,4), (42,4), (41,3), (41,3), (41,3), (40,3), (40,3), (40,3), (39,3), (39,3), (38,2), (38,2), (38,2), (37,2), (37,2), (37,2), (36,2), (36,2)]
  entries[r.val]?.getD (0,0)

private theorem fits46 : ∀ r : Fin 37,
    Fits Pass99.W3.table (428+r.val) (params46 r).1
      (46*23025/10000) (47*23026/10000) (family (params46 r).2) := by
  decide +kernel

private def params47 (r : Fin 37) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(50,8), (50,8), (49,7), (49,7), (48,7), (48,7), (48,6), (47,6), (47,6), (47,6), (46,6), (46,5), (46,5), (45,5), (45,5), (44,5), (44,5), (44,4), (43,4), (43,4), (43,4), (42,4), (42,4), (41,4), (41,3), (41,3), (40,3), (40,3), (40,3), (39,3), (39,3), (39,3), (38,2), (38,2), (37,2), (37,2), (37,2)]
  entries[r.val]?.getD (0,0)

private theorem fits47 : ∀ r : Fin 37,
    Fits Pass99.W3.table (428+r.val) (params47 r).1
      (47*23025/10000) (48*23026/10000) (family (params47 r).2) := by
  decide +kernel

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 2 (X x))
    (j : Fin 480) (hj : 428≤j.val) (hu : j.val<465) : CellBound Pass99.W3.table 2 x j := by
  have ha : (Pass99.W3.table.a:ℝ)=siftExponent 2 := by norm_num [Pass99.W3.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^43≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^48 := hi.2
  by_cases h46 : X x ≤ (10:ℝ)^46
  · exact segment Pass99.W3.certified ha hx hi hlow h46 hj hu params43 fits43
  by_cases h47 : X x ≤ (10:ℝ)^47
  · exact segment Pass99.W3.certified ha hx hi (le_of_not_ge h46) h47 hj hu params46 fits46
  exact segment Pass99.W3.certified ha hx hi (le_of_not_ge h47) hhigh hj hu params47 fits47

end Subcubic.Pass100.W3
