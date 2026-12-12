import Mathlib.Tactic.NormNum


namespace CrowdSharp.Lemmas

/-- Fundamental Pell Identities for D = 3 and D = 5 -/
noncomputable def lem_b69_pell_d3_d5_witness_spec : Prop :=
  (∃ x y : ℕ, 1 ≤ y ∧ x ^ 2 = 3 * y ^ 2 + 1) ∧ (∃ u v : ℕ, 1 ≤ v ∧ u ^ 2 = 5 * v ^ 2 + 1)

theorem target_lemma : lem_b69_pell_d3_d5_witness_spec := by
  exact ⟨⟨2,1,by norm_num,by norm_num⟩,⟨9,4,by norm_num,by norm_num⟩⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
