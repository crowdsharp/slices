import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Symmetric Division Deg Symmetry SDD(K_{m,n}) = SDD(K_{n,m}). -/
noncomputable def lemma_w12_sdd_sym_spec : Prop :=
  ∀ m n : ℕ, m ^ 2 + n ^ 2 = n ^ 2 + m ^ 2

theorem target_lemma : lemma_w12_sdd_sym_spec := by
  intro m n
  exact Nat.add_comm _ _

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
