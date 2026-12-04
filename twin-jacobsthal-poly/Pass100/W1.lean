import Pass100.Segment
import Pass99.W1

namespace Subcubic.Pass100.W1
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params38 (r : Fin 44) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(44,6), (44,6), (43,5), (43,5), (43,5), (42,5), (42,5), (42,5), (42,5), (41,4), (41,4), (41,4), (40,4), (40,4), (40,4), (39,4), (39,4), (39,4), (39,3), (38,3), (38,3), (38,3), (37,3), (37,3), (37,3), (37,3), (36,3), (36,2), (36,2), (35,2), (35,2), (35,2), (35,2), (34,2), (34,2), (34,2), (33,2), (33,2), (33,2), (32,1), (32,1), (32,1), (32,1), (31,1)]
  entries[r.val]?.getD (0,0)

private theorem fits38 : ∀ r : Fin 44,
    Fits Pass99.W1.table (415+r.val) (params38 r).1
      (38*23025/10000) (39*23026/10000) (family (params38 r).2) := by
  decide +kernel

private def params39 (r : Fin 44) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(45,7), (45,6), (44,6), (44,6), (44,6), (44,6), (43,6), (43,5), (43,5), (42,5), (42,5), (42,5), (41,5), (41,4), (41,4), (41,4), (40,4), (40,4), (40,4), (39,4), (39,4), (39,4), (38,3), (38,3), (38,3), (38,3), (37,3), (37,3), (37,3), (36,3), (36,3), (36,2), (35,2), (35,2), (35,2), (35,2), (34,2), (34,2), (34,2), (33,2), (33,2), (33,2), (32,2), (32,1)]
  entries[r.val]?.getD (0,0)

private theorem fits39 : ∀ r : Fin 44,
    Fits Pass99.W1.table (415+r.val) (params39 r).1
      (39*23025/10000) (40*23026/10000) (family (params39 r).2) := by
  decide +kernel

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 0 (X x))
    (j : Fin 480) (hj : 415≤j.val) (hu : j.val<459) : CellBound Pass99.W1.table 0 x j := by
  have ha : (Pass99.W1.table.a:ℝ)=siftExponent 0 := by norm_num [Pass99.W1.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^38≤X x := le_trans (by norm_num [windowStart] : (10:ℝ)^38≤windowStart) hi.1
  have hhigh : X x≤(10:ℝ)^40 := hi.2
  by_cases h39 : X x ≤ (10:ℝ)^39
  · exact segment Pass99.W1.certified ha hx hi hlow h39 hj hu params38 fits38
  exact segment Pass99.W1.certified ha hx hi (le_of_not_ge h39) hhigh hj hu params39 fits39

end Subcubic.Pass100.W1
