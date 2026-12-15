import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Asymptotic Hamming Rate Upper Bound ≤ 1. -/
noncomputable def lemma_w9_hamming_rate_le_one_spec : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → 1 + p * (Real.log p / Real.log 2) + (1 - p) * (Real.log (1 - p) / Real.log 2) ≤ 1

theorem target_lemma : lemma_w9_hamming_rate_le_one_spec := by
  intro p hp hp1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : 0 ≤ p := hp.le
  have h₂ : 0 ≤ 1-p := by linarith
  have ha := mul_nonpos_of_nonneg_of_nonpos h₁
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le hp1.le) h2.le)
  have hb := mul_nonpos_of_nonneg_of_nonpos h₂
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h₂ (by linarith)) h2.le)
  linarith only [ha,hb]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
