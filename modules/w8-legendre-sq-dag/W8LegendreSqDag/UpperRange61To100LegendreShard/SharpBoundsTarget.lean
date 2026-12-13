import W8LegendreSqDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace W8LegendreSqDag.UpperRange61To100LegendreShard


theorem legendre_n61_to_100_ok : W8LegendreSqDag.Specs.UpperRange61To100LegendreShardSpec := by
  intro n hn hle
  interval_cases n
  · exact ⟨3727, by norm_num, by decide, by decide⟩
  · exact ⟨3847, by norm_num, by decide, by decide⟩
  · exact ⟨3989, by norm_num, by decide, by decide⟩
  · exact ⟨4099, by norm_num, by decide, by decide⟩
  · exact ⟨4229, by norm_num, by decide, by decide⟩
  · exact ⟨4357, by norm_num, by decide, by decide⟩
  · exact ⟨4493, by norm_num, by decide, by decide⟩
  · exact ⟨4637, by norm_num, by decide, by decide⟩
  · exact ⟨4783, by norm_num, by decide, by decide⟩
  · exact ⟨4903, by norm_num, by decide, by decide⟩
  · exact ⟨5051, by norm_num, by decide, by decide⟩
  · exact ⟨5189, by norm_num, by decide, by decide⟩
  · exact ⟨5333, by norm_num, by decide, by decide⟩
  · exact ⟨5477, by norm_num, by decide, by decide⟩
  · exact ⟨5639, by norm_num, by decide, by decide⟩
  · exact ⟨5779, by norm_num, by decide, by decide⟩
  · exact ⟨5939, by norm_num, by decide, by decide⟩
  · exact ⟨6089, by norm_num, by decide, by decide⟩
  · exact ⟨6247, by norm_num, by decide, by decide⟩
  · exact ⟨6421, by norm_num, by decide, by decide⟩
  · exact ⟨6563, by norm_num, by decide, by decide⟩
  · exact ⟨6733, by norm_num, by decide, by decide⟩
  · exact ⟨6899, by norm_num, by decide, by decide⟩
  · exact ⟨7057, by norm_num, by decide, by decide⟩
  · exact ⟨7229, by norm_num, by decide, by decide⟩
  · exact ⟨7411, by norm_num, by decide, by decide⟩
  · exact ⟨7573, by norm_num, by decide, by decide⟩
  · exact ⟨7753, by norm_num, by decide, by decide⟩
  · exact ⟨7927, by norm_num, by decide, by decide⟩
  · exact ⟨8101, by norm_num, by decide, by decide⟩
  · exact ⟨8287, by norm_num, by decide, by decide⟩
  · exact ⟨8467, by norm_num, by decide, by decide⟩
  · exact ⟨8663, by norm_num, by decide, by decide⟩
  · exact ⟨8837, by norm_num, by decide, by decide⟩
  · exact ⟨9029, by norm_num, by decide, by decide⟩
  · exact ⟨9221, by norm_num, by decide, by decide⟩
  · exact ⟨9413, by norm_num, by decide, by decide⟩
  · exact ⟨9613, by norm_num, by decide, by decide⟩
  · exact ⟨9803, by norm_num, by decide, by decide⟩
  · exact ⟨10007, by norm_num, by decide, by decide⟩

end W8LegendreSqDag.UpperRange61To100LegendreShard
