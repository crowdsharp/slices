import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Even Cycle Wiener Monotonicity k ≤ m → k³ ≤ m³. -/
noncomputable def lemma_w7_wiener_even_cycle_monotone_spec : Prop :=
  ∀ k m : ℕ, k ≤ m → k ^ 3 ≤ m ^ 3

theorem target_lemma : lemma_w7_wiener_even_cycle_monotone_spec := by
  intro k m h
  exact Nat.pow_le_pow_left h 3

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
