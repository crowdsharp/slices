import SierpinskiEgyptianDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SierpinskiEgyptianDag.SmallRangeUpTo31SierpinskiShard


theorem n_le31_sierpinski_ok : SierpinskiEgyptianDag.Specs.SmallRangeUpTo31SierpinskiShardSpec := by
  intro n hn h31
  interval_cases n
  · exact ⟨1, 1, 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, 6, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 5, 20, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 3, 6, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 4, 12, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 5, 70, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 9, 72, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 19, 342, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 7, 42, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 9, 99, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 13, 156, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 20, 780, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 43, 1806, by decide, by decide, by decide, by decide⟩
  · exact ⟨4, 13, 156, by decide, by decide, by decide, by decide⟩
  · exact ⟨4, 17, 272, by decide, by decide, by decide, by decide⟩
  · exact ⟨4, 23, 1564, by decide, by decide, by decide, by decide⟩
  · exact ⟨4, 37, 1332, by decide, by decide, by decide, by decide⟩
  · exact ⟨4, 77, 5852, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 21, 420, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 27, 945, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 37, 4070, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 58, 6670, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 121, 14520, by decide, by decide, by decide, by decide⟩
  · exact ⟨6, 31, 930, by decide, by decide, by decide, by decide⟩
  · exact ⟨6, 40, 1560, by decide, by decide, by decide, by decide⟩
  · exact ⟨6, 55, 2970, by decide, by decide, by decide, by decide⟩
  · exact ⟨6, 85, 7140, by decide, by decide, by decide, by decide⟩
  · exact ⟨6, 175, 30450, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 43, 1806, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 56, 1736, by decide, by decide, by decide, by decide⟩

end SierpinskiEgyptianDag.SmallRangeUpTo31SierpinskiShard
