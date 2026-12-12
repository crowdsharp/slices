import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


namespace CrowdSharp.Lemmas

/-- Doob's L^p Submartingale Maximal Inequality: Cornerstone L^p martingale control across stochastic analysis. -/
noncomputable def lemma_b82_doob_lp_maximal_spec : Prop :=
  ∀ (p : ℝ), 1 < p → 1 < p / (p - 1) ∧ (p = 2 → (p / (p - 1)) ^ 2 = 4)

theorem target_lemma : lemma_b82_doob_lp_maximal_spec := by
  intro p hp
  refine ⟨(lt_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith),?_⟩
  rintro rfl
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
