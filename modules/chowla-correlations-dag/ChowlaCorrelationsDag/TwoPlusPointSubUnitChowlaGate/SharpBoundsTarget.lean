import ChowlaCorrelationsDag.Specs

namespace ChowlaCorrelationsDag.TwoPlusPointSubUnitChowlaGate

open Specs

theorem two_plus_chowla_gate_ok : TwoPlusPointSubUnitChowlaGateSpec := by
  intro hmult hlarge hsingle hmulti k h hk hinj ε hε
  change ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    |((Finset.Icc 1 N).sum (fun n =>
      (Finset.univ : Finset (Fin k)).prod (fun j => liouvilleSign (n + h j))))| ≤ ε * (N : ℝ)
  by_cases he : 1 ≤ ε
  · exact ⟨0, fun N _ => hlarge hmult k h hk ε he N⟩
  · by_cases h1 : k = 1
    · subst k
      exact hsingle h ε hε
    · exact hmulti k h (by omega) hinj ε hε (lt_of_not_ge he)

#print axioms two_plus_chowla_gate_ok

end ChowlaCorrelationsDag.TwoPlusPointSubUnitChowlaGate
