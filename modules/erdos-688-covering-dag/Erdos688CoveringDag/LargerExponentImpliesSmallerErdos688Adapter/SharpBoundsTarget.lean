import Erdos688CoveringDag.Specs

namespace Erdos688CoveringDag.LargerExponentImpliesSmallerErdos688Adapter

theorem exp_mono_erdos688_ok : Specs.LargerExponentImpliesSmallerErdos688AdapterSpec := by
  intro ε₁ ε₂ h₁ h₁₂ h
  obtain ⟨N₀,hN₀⟩ := h
  refine ⟨max N₀ 1,fun n hn => ?_⟩
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right N₀ 1).trans hn
  have hceil : Nat.ceil ((n:ℝ)^ε₁) ≤ Nat.ceil ((n:ℝ)^ε₂) :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hnR h₁₂)
  obtain ⟨a,ha⟩ := hN₀ n ((le_max_left _ _).trans hn)
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨p,hp,heq⟩ := ha m hm
  obtain ⟨⟨hl,hu⟩,hprime⟩ := Finset.mem_filter.mp hp |>.imp_left Finset.mem_Icc.mp
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hceil.trans hl,hu⟩,hprime⟩,heq⟩

#print axioms exp_mono_erdos688_ok
end Erdos688CoveringDag.LargerExponentImpliesSmallerErdos688Adapter
