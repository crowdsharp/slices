import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Symmetric LLL Threshold Strictly Below 1/2 for d ≥ 1. -/
noncomputable def lemma_w4_comp_lll_lt_half_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → 1 / (Real.exp 1 * ((d : ℝ) + 1)) < 1 / 2

theorem target_lemma : lemma_w4_comp_lll_lt_half_spec := by
  unfold lemma_w4_comp_lll_lt_half_spec
  intro d hd
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hD : (2 : ℝ) < Real.exp 1 * ((d : ℝ) + 1) := by
    nlinarith only [hd', he, mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr he.le)]
  exact one_div_lt_one_div_of_lt (by norm_num) hD

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
