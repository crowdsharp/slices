import RecamanSurjectiveDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace RecamanSurjectiveDag.PrefixZeroToEighteenRecamanShard131


set_option maxRecDepth 8192 in
theorem prefix_18_recaman_131_ok : RecamanSurjectiveDag.Specs.PrefixZeroToEighteenRecamanShard131Spec := by
  intro m hm
  interval_cases m
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨131, by decide, rfl⟩
  · exact ⟨129, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨16, by decide, rfl⟩
  · exact ⟨14, by decide, rfl⟩
  · exact ⟨12, by decide, rfl⟩
  · exact ⟨10, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨31, by decide, rfl⟩
  · exact ⟨29, by decide, rfl⟩
  · exact ⟨27, by decide, rfl⟩
  · exact ⟨25, by decide, rfl⟩
  · exact ⟨23, by decide, rfl⟩

end RecamanSurjectiveDag.PrefixZeroToEighteenRecamanShard131
