import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Positivity of Bloom Optimal Hash Count r·ln 2 > 0. -/
noncomputable def lemma_w4_comp_bloom_kopt_pos_spec : Prop :=
  ∀ r : ℕ, 1 ≤ r → (0 : ℝ) < (r : ℝ) * Real.log 2

theorem target_lemma : lemma_w4_comp_bloom_kopt_pos_spec := by
  unfold lemma_w4_comp_bloom_kopt_pos_spec
  intro r hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  exact mul_pos hr' (Real.log_pos (by norm_num))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
