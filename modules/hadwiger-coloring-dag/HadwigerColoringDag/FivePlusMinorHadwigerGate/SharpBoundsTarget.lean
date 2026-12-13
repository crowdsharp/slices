import HadwigerColoringDag.Specs

open scoped Classical

namespace HadwigerColoringDag.FivePlusMinorHadwigerGate


theorem five_plus_hadwiger_gate_ok : HadwigerColoringDag.Specs.FivePlusMinorHadwigerGateSpec := by
  intro hFew hSmall hFour hLarge t n adj ht hloop hsym
  change (∃ col : Fin n → Fin (t - 1), ∀ u v, adj u v = true → col u ≠ col v) ∨
    Specs.HasKtMinor t n adj
  by_cases hf : n ≤ t - 1
  · exact Or.inl (hFew t n adj ht hf hloop)
  by_cases hs : t ≤ 3
  · exact hSmall t n adj ht hs hloop hsym
  by_cases h4 : t = 4
  · subst t
    exact hFour n adj hloop hsym
  exact hLarge t n adj (by omega) (by omega) hloop hsym

end HadwigerColoringDag.FivePlusMinorHadwigerGate
