import CernySynchronizingDag.Specs

open scoped Classical

namespace CernySynchronizingDag.ThreePlusNonConstantCernyGate


theorem three_plus_cerny_gate_ok : CernySynchronizingDag.Specs.ThreePlusNonConstantCernyGateSpec := by
  intro hsmall hconstant _ htail n k δ hn hreset
  change ∃ L w q_star, L ≤ (n - 1) ^ 2 ∧ Specs.IsResetWordOfLen n k L δ w q_star
  by_cases h : n ≤ 2
  · exact hsmall n k δ hn h hreset
  by_cases hconst : ∃ (a₀ : Fin k) (q_star : Fin n), ∀ q : Fin n, δ a₀ q = q_star
  · exact hconstant n k δ (by omega) hconst
  · exact htail n k δ (by omega) hconst hreset

end CernySynchronizingDag.ThreePlusNonConstantCernyGate
