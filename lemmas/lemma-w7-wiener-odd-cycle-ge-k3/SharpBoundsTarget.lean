import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Odd Cycle Wiener Dominates Even W(C_{2k+1}) ≥ k³. -/
noncomputable def lemma_w7_wiener_odd_cycle_ge_k3_spec : Prop :=
  ∀ k : ℕ, k ^ 3 ≤ (k * (k + 1) * (2 * k + 1)) / 2

theorem target_lemma : lemma_w7_wiener_odd_cycle_ge_k3_spec := by
  intro k
  apply (Nat.le_div_iff_mul_le (by decide)).2
  nlinarith [Nat.zero_le (k*k)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
