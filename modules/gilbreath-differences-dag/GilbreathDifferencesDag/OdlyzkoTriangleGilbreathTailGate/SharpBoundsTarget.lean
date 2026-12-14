import GilbreathDifferencesDag.Specs

open scoped Classical

namespace GilbreathDifferencesDag.OdlyzkoTriangleGilbreathTailGate


theorem odlyzko_triangle_gilbreath_gate_ok : GilbreathDifferencesDag.Specs.OdlyzkoTriangleGilbreathTailGateSpec := by

  intro parity propagate first frontier M hM
  by_cases hM10 : M ≤ 10
  · exact first M hM hM10
  obtain ⟨m, hm, hmM, hl, ht⟩ := frontier M (by omega)
  have hgo : ∀ t L, 1 ≤ t → Specs.gilbreathRow t 0 = 1 →
      (∀ k, 1 ≤ k → k ≤ L → Specs.gilbreathRow t k ≤ 2) →
      Specs.gilbreathRow (t+L) 0 = 1 := by
    intro t L
    induction L generalizing t with
    | zero =>
      intro _ h0 _
      simpa using h0
    | succ L ih =>
      intro h1 h2 h3
      obtain ⟨hl', ht'⟩ := propagate parity t (L+1) h1 (by omega) h2 h3
      have hl1 : L + 1 - 1 = L := by omega
      rw [hl1] at ht'
      have hIx : t + (L+1) = t + 1 + L := by omega
      rw [hIx]
      exact ih (t+1) (by omega) hl' ht'
  have hfit : m + (M-m) = M := by omega
  exact hfit ▸ hgo m (M-m) hm hl ht


end GilbreathDifferencesDag.OdlyzkoTriangleGilbreathTailGate
