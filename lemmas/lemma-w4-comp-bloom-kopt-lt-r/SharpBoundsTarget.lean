import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Bloom Optimal Hash Count Lies Below Bits-Per-Key: r·ln 2 < r. -/
noncomputable def lemma_w4_comp_bloom_kopt_lt_r_spec : Prop :=
  ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.log 2 < (r : ℝ)

theorem target_lemma : lemma_w4_comp_bloom_kopt_lt_r_spec := by
  unfold lemma_w4_comp_bloom_kopt_lt_r_spec
  intro r hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlog := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  norm_num at hlog
  simpa only [mul_one] using mul_lt_mul_of_pos_left hlog hr'

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
