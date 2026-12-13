import W8LegendreSqDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace W8LegendreSqDag.MidRange31To60LegendreShard


theorem legendre_n31_to_60_ok : W8LegendreSqDag.Specs.MidRange31To60LegendreShardSpec := by
  intro n hn hle
  interval_cases n
  · exact ⟨967, by norm_num, by decide, by decide⟩
  · exact ⟨1031, by norm_num, by decide, by decide⟩
  · exact ⟨1091, by norm_num, by decide, by decide⟩
  · exact ⟨1163, by norm_num, by decide, by decide⟩
  · exact ⟨1229, by norm_num, by decide, by decide⟩
  · exact ⟨1297, by norm_num, by decide, by decide⟩
  · exact ⟨1373, by norm_num, by decide, by decide⟩
  · exact ⟨1447, by norm_num, by decide, by decide⟩
  · exact ⟨1523, by norm_num, by decide, by decide⟩
  · exact ⟨1601, by norm_num, by decide, by decide⟩
  · exact ⟨1693, by norm_num, by decide, by decide⟩
  · exact ⟨1777, by norm_num, by decide, by decide⟩
  · exact ⟨1861, by norm_num, by decide, by decide⟩
  · exact ⟨1949, by norm_num, by decide, by decide⟩
  · exact ⟨2027, by norm_num, by decide, by decide⟩
  · exact ⟨2129, by norm_num, by decide, by decide⟩
  · exact ⟨2213, by norm_num, by decide, by decide⟩
  · exact ⟨2309, by norm_num, by decide, by decide⟩
  · exact ⟨2411, by norm_num, by decide, by decide⟩
  · exact ⟨2503, by norm_num, by decide, by decide⟩
  · exact ⟨2609, by norm_num, by decide, by decide⟩
  · exact ⟨2707, by norm_num, by decide, by decide⟩
  · exact ⟨2819, by norm_num, by decide, by decide⟩
  · exact ⟨2917, by norm_num, by decide, by decide⟩
  · exact ⟨3037, by norm_num, by decide, by decide⟩
  · exact ⟨3137, by norm_num, by decide, by decide⟩
  · exact ⟨3251, by norm_num, by decide, by decide⟩
  · exact ⟨3371, by norm_num, by decide, by decide⟩
  · exact ⟨3491, by norm_num, by decide, by decide⟩
  · exact ⟨3607, by norm_num, by decide, by decide⟩

end W8LegendreSqDag.MidRange31To60LegendreShard
