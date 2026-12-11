import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Wheel Graph W_n Second Zagreb Index M₂(W_n) Nonnegativity -/
noncomputable def lemma_w13_wheel_zagreb2_nonneg_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 0 ≤ (3 * (n : ℝ) * ((n : ℝ) + 3))

theorem target_lemma : lemma_w13_wheel_zagreb2_nonneg_spec := by
  intro n hn
  let t := (n:ℝ)-3
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : (54:ℝ) ≤ (3 * (n : ℝ) * ((n : ℝ) + 3)) := by
    calc
      (54:ℝ) ≤ 54 + ((27:ℝ)*t^1 + (3:ℝ)*t^2) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [t]; ring
  linarith only [lower]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
