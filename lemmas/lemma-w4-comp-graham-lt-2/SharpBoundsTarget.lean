import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Graham List Scheduling Strictly Beats 2: 2 - 1/m < 2 for m ≥ 1. -/
noncomputable def lemma_w4_comp_graham_lt_2_spec : Prop :=
  ∀ m : ℕ, 1 ≤ m → (2 : ℝ) - 1 / (m : ℝ) < 2

theorem target_lemma : lemma_w4_comp_graham_lt_2_spec := by
  intro m hm
  have hp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact sub_lt_self _ (one_div_pos.mpr hp)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
