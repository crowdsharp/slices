import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Cycle Graph C_n Second Zagreb Index M₂(C_n) Lower Bound -/
noncomputable def lemma_w16_cn_zagreb2_ge_base_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (12 : ℝ) ≤ (4 * (n : ℝ))

theorem target_lemma : lemma_w16_cn_zagreb2_ge_base_spec := by
  intro n hn
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
