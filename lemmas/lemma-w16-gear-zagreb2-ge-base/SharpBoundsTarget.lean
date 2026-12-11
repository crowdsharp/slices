import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Gear Graph G_n Second Zagreb Index M₂(G_n) Lower Bound -/
noncomputable def lemma_w16_gear_zagreb2_ge_base_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (63 : ℝ) ≤ (3 * ((n : ℝ) ^ 2) + 12 * (n : ℝ))

theorem target_lemma : lemma_w16_gear_zagreb2_ge_base_spec := by
  intro n hn
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [h, sq_nonneg ((n:ℝ)-3)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
