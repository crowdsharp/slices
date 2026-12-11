import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Hardy–Littlewood Twin-Prime Euler Factor Positivity: 0 < p(p-2)/(p-1)² < 1 -/
noncomputable def lem_b61_hl_c2_factor_bound_spec : Prop :=
  ∀ p : ℕ, 3 ≤ p →
    0 < ((p : ℝ) * ((p : ℝ) - 2)) / (((p : ℝ) - 1) ^ 2) ∧
    ((p : ℝ) * ((p : ℝ) - 2)) / (((p : ℝ) - 1) ^ 2) < 1

theorem target_lemma : lem_b61_hl_c2_factor_bound_spec := by
  intro p hp
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hs := sq_pos_of_pos (show (0:ℝ) < p-1 by linarith)
  refine ⟨div_pos (mul_pos (by linarith) (by linarith)) hs, ?_⟩
  exact (div_lt_iff₀ hs).mpr (by nlinarith only)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
