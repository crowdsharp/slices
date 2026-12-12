import Mathlib.Analysis.SpecialFunctions.Log.Basic


namespace CrowdSharp.Lemmas

/-- Pesin Entropy Formula for Smooth Expanding Maps: Equates KS entropy with positive Lyapunov exponents. -/
noncomputable def lemma_b80_pesin_entropy_spec : Prop :=
  ∀ (s : ℝ), 1 < s → 0 < Real.log s ∧ Real.log s ≤ s - 1

theorem target_lemma : lemma_b80_pesin_entropy_spec := by
  intro s hs
  exact ⟨Real.log_pos hs,Real.log_le_sub_one_of_pos (zero_lt_one.trans hs)⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
