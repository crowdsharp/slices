import W8LegendreSqDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace W8LegendreSqDag.SmallRange1To30LegendreShard


theorem legendre_n1_to_30_ok : W8LegendreSqDag.Specs.SmallRange1To30LegendreShardSpec := by
  intro n hn hle
  interval_cases n
  · exact ⟨2, by norm_num, by decide, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩
  · exact ⟨29, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨53, by norm_num, by decide, by decide⟩
  · exact ⟨67, by norm_num, by decide, by decide⟩
  · exact ⟨83, by norm_num, by decide, by decide⟩
  · exact ⟨101, by norm_num, by decide, by decide⟩
  · exact ⟨127, by norm_num, by decide, by decide⟩
  · exact ⟨149, by norm_num, by decide, by decide⟩
  · exact ⟨173, by norm_num, by decide, by decide⟩
  · exact ⟨197, by norm_num, by decide, by decide⟩
  · exact ⟨227, by norm_num, by decide, by decide⟩
  · exact ⟨257, by norm_num, by decide, by decide⟩
  · exact ⟨293, by norm_num, by decide, by decide⟩
  · exact ⟨331, by norm_num, by decide, by decide⟩
  · exact ⟨367, by norm_num, by decide, by decide⟩
  · exact ⟨401, by norm_num, by decide, by decide⟩
  · exact ⟨443, by norm_num, by decide, by decide⟩
  · exact ⟨487, by norm_num, by decide, by decide⟩
  · exact ⟨541, by norm_num, by decide, by decide⟩
  · exact ⟨577, by norm_num, by decide, by decide⟩
  · exact ⟨631, by norm_num, by decide, by decide⟩
  · exact ⟨677, by norm_num, by decide, by decide⟩
  · exact ⟨733, by norm_num, by decide, by decide⟩
  · exact ⟨787, by norm_num, by decide, by decide⟩
  · exact ⟨853, by norm_num, by decide, by decide⟩
  · exact ⟨907, by norm_num, by decide, by decide⟩

end W8LegendreSqDag.SmallRange1To30LegendreShard
