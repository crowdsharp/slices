import ErdosMollinWalshDag.Specs

open scoped Classical

namespace ErdosMollinWalshDag.ThreeModFourPowerfulEliminator


theorem three_mod_four_emw_ok : ErdosMollinWalshDag.Specs.ThreeModFourPowerfulEliminatorSpec := by
  intro n h₀ h₁ h₂
  have divFour (a : ℕ) (h : Specs.IsPowerfulNat a) (h₂ : 2 ∣ a) : 4 ∣ a :=
    h.2 2 Nat.prime_two h₂
  have hp : ¬ 2 ∣ n := by
    intro he
    have h₀' := divFour n h₀ he
    have h₂' := divFour (n+2) h₂ (by omega)
    omega
  have hm := divFour (n+1) h₁ (by omega)
  exact ⟨by omega, hm⟩

end ErdosMollinWalshDag.ThreeModFourPowerfulEliminator
