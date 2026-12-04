import Pass100.Segment
import Pass99.W4

namespace Subcubic.Pass100.W4
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params48 (r : Fin 30) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(43,6), (42,6), (42,5), (42,5), (41,5), (41,5), (41,4), (40,4), (40,4), (39,4), (39,4), (39,4), (38,3), (38,3), (37,3), (37,3), (37,3), (36,3), (36,3), (36,2), (35,2), (35,2), (34,2), (34,2), (34,2), (33,2), (33,2), (33,1), (32,1), (32,1)]
  entries[r.val]?.getD (0,0)

private theorem fits48 : ∀ r : Fin 30,
    Fits Pass99.W4.table (444+r.val) (params48 r).1
      (48*23025/10000) (53*23026/10000) (family (params48 r).2) := by
  decide +kernel

private def params53 (r : Fin 30) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(47,7), (47,6), (47,6), (46,6), (46,6), (45,5), (45,5), (44,5), (44,5), (44,5), (43,4), (43,4), (42,4), (42,4), (41,4), (41,4), (41,3), (40,3), (40,3), (39,3), (39,3), (38,3), (38,2), (38,2), (37,2), (37,2), (36,2), (36,2), (36,2), (35,2)]
  entries[r.val]?.getD (0,0)

private theorem fits53 : ∀ r : Fin 30,
    Fits Pass99.W4.table (444+r.val) (params53 r).1
      (53*23025/10000) (55*23026/10000) (family (params53 r).2) := by
  decide +kernel

private def params55 (r : Fin 30) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(49,7), (49,7), (48,7), (48,6), (47,6), (47,6), (47,6), (46,5), (46,5), (45,5), (45,5), (44,5), (44,4), (43,4), (43,4), (43,4), (42,4), (42,4), (41,3), (41,3), (40,3), (40,3), (40,3), (39,3), (39,2), (38,2), (38,2), (37,2), (37,2), (36,2)]
  entries[r.val]?.getD (0,0)

private theorem fits55 : ∀ r : Fin 30,
    Fits Pass99.W4.table (444+r.val) (params55 r).1
      (55*23025/10000) (56*23026/10000) (family (params55 r).2) := by
  decide +kernel

private def params56 (r : Fin 30) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(50,8), (50,7), (49,7), (49,7), (48,7), (48,6), (47,6), (47,6), (46,6), (46,5), (46,5), (45,5), (45,5), (44,5), (44,4), (43,4), (43,4), (42,4), (42,4), (42,4), (41,3), (41,3), (40,3), (40,3), (39,3), (39,3), (38,2), (38,2), (38,2), (37,2)]
  entries[r.val]?.getD (0,0)

private theorem fits56 : ∀ r : Fin 30,
    Fits Pass99.W4.table (444+r.val) (params56 r).1
      (56*23025/10000) (57*23026/10000) (family (params56 r).2) := by
  decide +kernel

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 3 (X x))
    (j : Fin 480) (hj : 444≤j.val) (hu : j.val<474) : CellBound Pass99.W4.table 3 x j := by
  have ha : (Pass99.W4.table.a:ℝ)=siftExponent 3 := by norm_num [Pass99.W4.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^48≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^57 := hi.2
  by_cases h53 : X x ≤ (10:ℝ)^53
  · exact segment Pass99.W4.certified ha hx hi hlow h53 hj hu params48 fits48
  by_cases h55 : X x ≤ (10:ℝ)^55
  · exact segment Pass99.W4.certified ha hx hi (le_of_not_ge h53) h55 hj hu params53 fits53
  by_cases h56 : X x ≤ (10:ℝ)^56
  · exact segment Pass99.W4.certified ha hx hi (le_of_not_ge h55) h56 hj hu params55 fits55
  exact segment Pass99.W4.certified ha hx hi (le_of_not_ge h56) hhigh hj hu params56 fits56

end Subcubic.Pass100.W4
