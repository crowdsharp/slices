import SierpinskiRieselDag.Specs
import Mathlib.Tactic.NormNum.Prime

namespace SierpinskiRieselDag.SmallOddMultipliersShard31

theorem small_odd_sierpinski_riesel_31_ok : Specs.SmallOddMultipliersShard31Spec := by
  intro k hk hbound
  have hcases : k = 1 ∨
      k = 3 ∨
      k = 5 ∨
      k = 7 ∨
      k = 9 ∨
      k = 11 ∨
      k = 13 ∨
      k = 15 ∨
      k = 17 ∨
      k = 19 ∨
      k = 21 ∨
      k = 23 ∨
      k = 25 ∨
      k = 27 ∨
      k = 29 ∨
      k = 31 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨2, by decide, by norm_num⟩⟩
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨2, by decide, by norm_num⟩⟩
  · exact ⟨⟨2, by decide, by norm_num⟩, ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨2, by decide, by norm_num⟩⟩
  · exact ⟨⟨2, by decide, by norm_num⟩, ⟨3, by decide, by norm_num⟩⟩
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨⟨3, by decide, by norm_num⟩, ⟨2, by decide, by norm_num⟩⟩
  · exact ⟨⟨6, by decide, by norm_num⟩, ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨4, by decide, by norm_num⟩⟩
  · exact ⟨⟨2, by decide, by norm_num⟩, ⟨3, by decide, by norm_num⟩⟩
  · exact ⟨⟨2, by decide, by norm_num⟩, ⟨1, by decide, by norm_num⟩⟩
  · exact ⟨⟨1, by decide, by norm_num⟩, ⟨4, by decide, by norm_num⟩⟩
  · exact ⟨⟨8, by decide, by norm_num⟩, ⟨1, by decide, by norm_num⟩⟩

end SierpinskiRieselDag.SmallOddMultipliersShard31
