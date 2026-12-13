import PollockTetrahedralDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace PollockTetrahedralDag.SmallRangeZeroToFiftyPollockShard


theorem n_le50_pollock_ok : PollockTetrahedralDag.Specs.SmallRangeZeroToFiftyPollockShardSpec := by
  intro n hn
  interval_cases n
  · exact ⟨0, 0, 0, 0, 0, rfl⟩
  · exact ⟨1, 0, 0, 0, 0, rfl⟩
  · exact ⟨1, 1, 0, 0, 0, rfl⟩
  · exact ⟨1, 1, 1, 0, 0, rfl⟩
  · exact ⟨2, 0, 0, 0, 0, rfl⟩
  · exact ⟨2, 1, 0, 0, 0, rfl⟩
  · exact ⟨2, 1, 1, 0, 0, rfl⟩
  · exact ⟨2, 1, 1, 1, 0, rfl⟩
  · exact ⟨2, 2, 0, 0, 0, rfl⟩
  · exact ⟨2, 2, 1, 0, 0, rfl⟩
  · exact ⟨3, 0, 0, 0, 0, rfl⟩
  · exact ⟨3, 1, 0, 0, 0, rfl⟩
  · exact ⟨3, 1, 1, 0, 0, rfl⟩
  · exact ⟨3, 1, 1, 1, 0, rfl⟩
  · exact ⟨3, 2, 0, 0, 0, rfl⟩
  · exact ⟨3, 2, 1, 0, 0, rfl⟩
  · exact ⟨3, 2, 1, 1, 0, rfl⟩
  · exact ⟨3, 2, 1, 1, 1, rfl⟩
  · exact ⟨3, 2, 2, 0, 0, rfl⟩
  · exact ⟨3, 2, 2, 1, 0, rfl⟩
  · exact ⟨4, 0, 0, 0, 0, rfl⟩
  · exact ⟨4, 1, 0, 0, 0, rfl⟩
  · exact ⟨4, 1, 1, 0, 0, rfl⟩
  · exact ⟨4, 1, 1, 1, 0, rfl⟩
  · exact ⟨4, 2, 0, 0, 0, rfl⟩
  · exact ⟨4, 2, 1, 0, 0, rfl⟩
  · exact ⟨4, 2, 1, 1, 0, rfl⟩
  · exact ⟨4, 2, 1, 1, 1, rfl⟩
  · exact ⟨4, 2, 2, 0, 0, rfl⟩
  · exact ⟨4, 2, 2, 1, 0, rfl⟩
  · exact ⟨4, 3, 0, 0, 0, rfl⟩
  · exact ⟨4, 3, 1, 0, 0, rfl⟩
  · exact ⟨4, 3, 1, 1, 0, rfl⟩
  · exact ⟨4, 3, 1, 1, 1, rfl⟩
  · exact ⟨4, 3, 2, 0, 0, rfl⟩
  · exact ⟨5, 0, 0, 0, 0, rfl⟩
  · exact ⟨5, 1, 0, 0, 0, rfl⟩
  · exact ⟨5, 1, 1, 0, 0, rfl⟩
  · exact ⟨5, 1, 1, 1, 0, rfl⟩
  · exact ⟨5, 2, 0, 0, 0, rfl⟩
  · exact ⟨5, 2, 1, 0, 0, rfl⟩
  · exact ⟨5, 2, 1, 1, 0, rfl⟩
  · exact ⟨5, 2, 1, 1, 1, rfl⟩
  · exact ⟨5, 2, 2, 0, 0, rfl⟩
  · exact ⟨5, 2, 2, 1, 0, rfl⟩
  · exact ⟨5, 3, 0, 0, 0, rfl⟩
  · exact ⟨5, 3, 1, 0, 0, rfl⟩
  · exact ⟨5, 3, 1, 1, 0, rfl⟩
  · exact ⟨5, 3, 1, 1, 1, rfl⟩
  · exact ⟨5, 3, 2, 0, 0, rfl⟩
  · exact ⟨5, 3, 2, 1, 0, rfl⟩

end PollockTetrahedralDag.SmallRangeZeroToFiftyPollockShard
