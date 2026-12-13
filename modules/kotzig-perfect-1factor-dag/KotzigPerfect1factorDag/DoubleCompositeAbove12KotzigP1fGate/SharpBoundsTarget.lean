import KotzigPerfect1factorDag.Specs

namespace KotzigPerfect1factorDag.DoubleCompositeAbove12KotzigP1fGate

open KotzigPerfect1factorDag.Specs

theorem double_comp_p1f_gate_ok : DoubleCompositeAbove12KotzigP1fGateSpec := by
  intro first second eight large n hn
  by_cases h₁ : Nat.Prime (2 * n - 1)
  · exact first n hn h₁
  by_cases h₂ : Nat.Prime n
  · have h₃ : 3 ≤ n := by
      by_contra! h
      have he : n = 2 := by omega
      subst n
      exact h₁ (by decide)
    exact second n h₃ h₂
  by_cases h₈ : n = 8
  · subst n
    exact eight
  have hlarge : 9 ≤ n := by
    by_contra! h
    have cases_n : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h₁ (by decide)
    · exact h₁ (by decide)
    · exact h₁ (by decide)
    · exact h₂ (by decide)
    · exact h₁ (by decide)
    · exact h₁ (by decide)
    · exact h₈ rfl
  exact large n hlarge h₂ h₁

#print axioms double_comp_p1f_gate_ok

end KotzigPerfect1factorDag.DoubleCompositeAbove12KotzigP1fGate
