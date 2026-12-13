import CollatzDynamicsDag.Specs

open CollatzDynamicsDag.Specs

namespace CollatzDynamicsDag.Mod16ResidueDescentEliminator

theorem mod16_residue_descent_ok : Mod16ResidueDescentEliminatorSpec := by
  intro n hn hclass
  by_cases heven : n % 2 = 0
  · refine ⟨1, le_rfl, ?_⟩
    change 1 ≤ collatzStep n ∧ collatzStep n < n
    simp only [collatzStep, heven, ite_true]
    omega
  by_cases hfour : n % 4 = 1
  · let a := n / 4
    have hna : n = 4 * a + 1 := by dsimp [a]; omega
    have ha : 1 ≤ a := by omega
    have h₁ : collatzStep (4 * a + 1) = 12 * a + 4 := by
      rw [collatzStep, if_neg (by omega)]
      omega
    have h₂ : collatzStep (12 * a + 4) = 6 * a + 2 := by
      rw [collatzStep, if_pos (by omega)]
      omega
    have h₃ : collatzStep (6 * a + 2) = 3 * a + 1 := by
      rw [collatzStep, if_pos (by omega)]
      omega
    refine ⟨3, by decide, ?_⟩
    change 1 ≤ collatzStep (collatzStep (collatzStep n)) ∧
      collatzStep (collatzStep (collatzStep n)) < n
    rw [hna, h₁, h₂, h₃]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hclass
    have hmod : n % 16 = 3 := by omega
    let a := n / 16
    have hna : n = 16 * a + 3 := by dsimp [a]; omega
    have h₁ : collatzStep (16 * a + 3) = 48 * a + 10 := by
      rw [collatzStep, if_neg (by omega)]
      omega
    have h₂ : collatzStep (48 * a + 10) = 24 * a + 5 := by
      rw [collatzStep, if_pos (by omega)]
      omega
    have h₃ : collatzStep (24 * a + 5) = 72 * a + 16 := by
      rw [collatzStep, if_neg (by omega)]
      omega
    have h₄ : collatzStep (72 * a + 16) = 36 * a + 8 := by
      rw [collatzStep, if_pos (by omega)]
      omega
    have h₅ : collatzStep (36 * a + 8) = 18 * a + 4 := by
      rw [collatzStep, if_pos (by omega)]
      omega
    have h₆ : collatzStep (18 * a + 4) = 9 * a + 2 := by
      rw [collatzStep, if_pos (by omega)]
      omega
    have hsteps : Nat.iterate collatzStep 6 n = 9 * a + 2 := by
      change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep n))))) = _
      rw [hna, h₁, h₂, h₃, h₄, h₅, h₆]
    refine ⟨6, by decide, ?_⟩
    rw [hsteps]
    omega

#print axioms mod16_residue_descent_ok

end CollatzDynamicsDag.Mod16ResidueDescentEliminator
