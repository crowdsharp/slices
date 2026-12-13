import WaringFourCubesDag.Specs

open scoped Classical

namespace WaringFourCubesDag.DavenportPlusFourFiveModNineGate


theorem davenport_four_five_mod9_gate_ok : WaringFourCubesDag.Specs.DavenportPlusFourFiveModNineGateSpec := by
  intro _ _ _ hregular hspecial
  obtain ⟨N₁,h₁⟩ := hregular
  obtain ⟨N₂,h₂⟩ := hspecial
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  by_cases h : N % 9 = 4 ∨ N % 9 = 5
  · exact h₂ N (Nat.le_trans (le_max_right N₁ N₂) hN) h
  · exact h₁ N (Nat.le_trans (le_max_left N₁ N₂) hN) (fun he => h (Or.inl he)) (fun he => h (Or.inr he))

end WaringFourCubesDag.DavenportPlusFourFiveModNineGate
