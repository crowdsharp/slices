import Pass100.Segment
import Pass99.W2

namespace Subcubic.Pass100.W2
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params40 (r : Fin 38) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(43,6), (43,6), (42,6), (42,5), (42,5), (41,5), (41,5), (41,5), (40,5), (40,4), (40,4), (39,4), (39,4), (39,4), (39,4), (38,4), (38,4), (38,3), (37,3), (37,3), (37,3), (36,3), (36,3), (36,3), (35,3), (35,3), (35,2), (35,2), (34,2), (34,2), (34,2), (33,2), (33,2), (33,2), (32,2), (32,2), (32,1), (31,1)]
  entries[r.val]?.getD (0,0)

private theorem fits40 : ∀ r : Fin 38,
    Fits Pass99.W2.table (426+r.val) (params40 r).1
      (40*23025/10000) (42*23026/10000) (family (params40 r).2) := by
  decide +kernel

private def params42 (r : Fin 38) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(45,7), (45,6), (44,6), (44,6), (44,6), (43,6), (43,5), (43,5), (42,5), (42,5), (42,5), (41,5), (41,4), (41,4), (41,4), (40,4), (40,4), (40,4), (39,4), (39,4), (39,3), (38,3), (38,3), (38,3), (37,3), (37,3), (37,3), (36,3), (36,3), (36,2), (35,2), (35,2), (35,2), (34,2), (34,2), (34,2), (33,2), (33,2)]
  entries[r.val]?.getD (0,0)

private theorem fits42 : ∀ r : Fin 38,
    Fits Pass99.W2.table (426+r.val) (params42 r).1
      (42*23025/10000) (43*23026/10000) (family (params42 r).2) := by
  decide +kernel

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 1 (X x))
    (j : Fin 480) (hj : 426≤j.val) (hu : j.val<464) : CellBound Pass99.W2.table 1 x j := by
  have ha : (Pass99.W2.table.a:ℝ)=siftExponent 1 := by norm_num [Pass99.W2.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^40≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^43 := hi.2
  by_cases h42 : X x ≤ (10:ℝ)^42
  · exact segment Pass99.W2.certified ha hx hi hlow h42 hj hu params40 fits40
  exact segment Pass99.W2.certified ha hx hi (le_of_not_ge h42) hhigh hj hu params42 fits42

end Subcubic.Pass100.W2
