import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Blaschke Factor Modulus-Squared Identity: ‖1 - ā z‖² - ‖z - a‖² = (1 - ‖a‖²)(1 - ‖z‖²) -/
noncomputable def lem_b71_blaschke_normsq_id_spec : Prop :=
  ∀ a z : ℂ, ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2)

theorem target_lemma : lem_b71_blaschke_normsq_id_spec := by
  intro a z
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
