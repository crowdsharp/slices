import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete Bipartite K_{n,n} First Zagreb M₁(K_{n,n}) Lower Bound -/
noncomputable def lemma_w16_knn_zagreb1_ge_base_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → (16 : ℝ) ≤ (2 * ((n : ℝ) ^ 3))

theorem target_lemma : lemma_w16_knn_zagreb1_ge_base_spec := by
  intro n hn
  let t := (n:ℝ)-2
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : (16:ℝ) ≤ (2 * ((n : ℝ) ^ 3)) := by
    calc
      (16:ℝ) ≤ 16 + ((24:ℝ)*t^1 + (12:ℝ)*t^2 + (2:ℝ)*t^3) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [t]; ring
  exact lower

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
