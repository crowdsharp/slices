import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Cycle Kirchhoff Index Dominates Complete Graph Kf(C_n) ≥ n - 1 for n ≥ 3. -/
noncomputable def lemma_w5_graph_kirchhoff_ge_kn_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → ((n : ℝ) - 1) ≤ (((n : ℝ) ^ 3 - (n : ℝ)) / 12)

theorem target_lemma : lemma_w5_graph_kirchhoff_ge_kn_spec := by
  intro n hn
  have h : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnon : 0 ≤ ((n:ℝ)-1)*((n:ℝ)-3)*((n:ℝ)+4) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith only [hnon]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
