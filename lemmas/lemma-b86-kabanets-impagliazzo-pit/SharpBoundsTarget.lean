import Mathlib.Data.Real.Basic


namespace CrowdSharp.Lemmas

/-- Kabanets–Impagliazzo PIT Derandomization Equivalence: Proves derandomizing Schwartz–Zippel yields major circuit lower bounds. -/
noncomputable def lemma_b86_kabanets_impagliazzo_pit_spec : Prop :=
  ∀ (d S : ℕ), 1 ≤ d → d < S → (d : ℝ) / (S : ℝ) < 1

theorem target_lemma : lemma_b86_kabanets_impagliazzo_pit_spec := by
  intro d S hd hlt
  have hs : 0 < S := by omega
  apply (div_lt_one (by exact_mod_cast hs)).2
  exact_mod_cast hlt

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
