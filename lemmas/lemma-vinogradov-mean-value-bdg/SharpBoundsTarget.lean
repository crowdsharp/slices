import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace CrowdSharp.Lemmas

/-- Trivial diagonal lower bound for Vinogradov's mean value: J_{s,k}(X) ≥ X^s (from x_i = y_i). -/
def vinogradov_diagonal_lower_spec : Prop :=
  ∀ (X s : ℕ), 1 ≤ X →
    X ^ s ≤ (Fintype.card (Fin s → Fin X))

theorem target_lemma : vinogradov_diagonal_lower_spec := by
  intro X s _
  simp [Fintype.card_fun]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
