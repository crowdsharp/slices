import Mathlib.Analysis.Complex.Exponential


namespace CrowdSharp.Lemmas

/-- Elementary Exponential Growth Lemma: 1 + a ≤ exp(a) -/
noncomputable def lem_b62_gronwall_one_plus_exp_spec : Prop :=
  ∀ a : ℝ, 1 + a ≤ Real.exp a

theorem target_lemma : lem_b62_gronwall_one_plus_exp_spec := by
  intro a
  simpa only [add_comm] using Real.add_one_le_exp a

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
