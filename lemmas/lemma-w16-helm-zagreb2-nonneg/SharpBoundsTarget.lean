import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Helm Graph H_n Second Zagreb Index M₂(H_n) ≥ 0 -/
noncomputable def lemma_w16_helm_zagreb2_nonneg_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 0 ≤ (4 * ((n : ℝ) ^ 2) + 20 * (n : ℝ))

theorem target_lemma : lemma_w16_helm_zagreb2_nonneg_spec := by
  intro n hn
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [h, sq_nonneg ((n:ℝ)-3)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
