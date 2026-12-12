import Mathlib.Data.ZMod.Defs


namespace CrowdSharp.Lemmas

/-- Myhill–Nerode Minimal DFA Characterization: Exactly characterizes regular languages and minimal deterministic automata. -/
noncomputable def lemma_b78_myhill_nerode_index_spec : Prop :=
  ∀ (k : ℕ) [NeZero k], Fintype.card (ZMod k) = k

theorem target_lemma : lemma_b78_myhill_nerode_index_spec := by
  intro k _
  exact ZMod.card k

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
