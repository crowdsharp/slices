import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Even Cycle Wiener Index Positivity W(C_{2k}) = k³ ≥ 1. -/
noncomputable def lemma_w7_wiener_even_cycle_pos_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k → 1 ≤ k ^ 3

theorem target_lemma : lemma_w7_wiener_even_cycle_pos_spec := by
  intro k hk
  exact Nat.pow_le_pow_left hk 3

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
