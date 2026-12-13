import ErdosMollinWalshDag.Specs

open scoped Classical

namespace ErdosMollinWalshDag.ThreeModFourBeyond1000PowerfulGate


theorem three_mod_four_emw_gate_ok : ErdosMollinWalshDag.Specs.ThreeModFourBeyond1000PowerfulGateSpec := by
  intro hmod hcop hprefix htail hbad
  obtain ⟨n, hn, h₀, h₁, h₂⟩ := hbad
  have hP : Specs.IsPowerfulNat n ∧ Specs.IsPowerfulNat (n + 1) ∧ Specs.IsPowerfulNat (n + 2) :=
    ⟨⟨hn, h₀⟩, ⟨by omega, h₁⟩, ⟨by omega, h₂⟩⟩
  by_cases h : n ≤ 1000
  · exact hprefix.2 n hn h hP
  · have hr := (hmod n hP.1 hP.2.1 hP.2.2).1
    obtain ⟨hc₀, hc₁, hc₂⟩ := hcop n hr
    exact htail n (by omega) hr hc₀ hc₁ hc₂ hP

end ErdosMollinWalshDag.ThreeModFourBeyond1000PowerfulGate
