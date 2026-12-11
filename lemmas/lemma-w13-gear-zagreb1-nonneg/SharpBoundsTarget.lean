import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Gear Graph G_n First Zagreb Index M₁(G_n) Nonnegativity -/
noncomputable def lemma_w13_gear_zagreb1_nonneg_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 0 ≤ ((n : ℝ) ^ 2 + 13 * (n : ℝ))

theorem target_lemma : lemma_w13_gear_zagreb1_nonneg_spec := by
  intro n hn
  let t := (n:ℝ)-3
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : (48:ℝ) ≤ ((n : ℝ) ^ 2 + 13 * (n : ℝ)) := by
    calc
      (48:ℝ) ≤ 48 + ((19:ℝ)*t^1 + (1:ℝ)*t^2) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [t]; ring
  linarith only [lower]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
