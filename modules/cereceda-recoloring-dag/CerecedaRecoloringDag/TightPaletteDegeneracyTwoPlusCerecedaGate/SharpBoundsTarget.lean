import CerecedaRecoloringDag.Specs

namespace CerecedaRecoloringDag.TightPaletteDegeneracyTwoPlusCerecedaGate

open Specs

theorem tight_palette_cereceda_gate_ok : TightPaletteDegeneracyTwoPlusCerecedaGateSpec := by
  intro hone hgenerous _ htight d hd
  by_cases h : d = 1
  · subst d
    obtain ⟨C, hC⟩ := hone
    exact ⟨C, hC⟩
  · obtain ⟨C, hC, hband⟩ := htight d (by omega)
    refine ⟨C, ?_⟩
    intro n k adj hk hloop hsym hdeg α β hα hβ
    by_cases hsmall : k ≤ 2 * d + 1
    · exact hband n k adj hk hsmall hloop hsym hdeg α β hα hβ
    · obtain ⟨L, seq, hL, hstart, hstop, hproper, hstep⟩ :=
        hgenerous d n k adj hd (by omega) hloop hsym hdeg α β hα hβ
      exact ⟨L, seq, hL.trans (Nat.mul_le_mul_right _ hC), hstart, hstop, hproper, hstep⟩

#print axioms tight_palette_cereceda_gate_ok

end CerecedaRecoloringDag.TightPaletteDegeneracyTwoPlusCerecedaGate
