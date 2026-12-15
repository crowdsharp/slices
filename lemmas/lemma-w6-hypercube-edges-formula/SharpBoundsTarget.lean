import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hypercube Q_d Edge Count |E(Q_d)| = d · 2^{d-1}. -/
noncomputable def lemma_w6_hypercube_edges_formula_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → d * 2 ^ d = 2 * (d * 2 ^ (d - 1))

theorem target_lemma : lemma_w6_hypercube_edges_formula_spec := by
  intro d hd
  obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
