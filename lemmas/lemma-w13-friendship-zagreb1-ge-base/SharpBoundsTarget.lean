import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Friendship Graph F_n First Zagreb Index M₁(F_n) Lower Bound -/
noncomputable def lemma_w13_friendship_zagreb1_ge_base_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (60 : ℝ) ≤ (4 * ((n : ℝ) ^ 2) + 8 * (n : ℝ))

theorem target_lemma : lemma_w13_friendship_zagreb1_ge_base_spec := by
  intro n hn
  let t := (n:ℝ)-3
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : (60:ℝ) ≤ (4 * ((n : ℝ) ^ 2) + 8 * (n : ℝ)) := by
    calc
      (60:ℝ) ≤ 60 + ((32:ℝ)*t^1 + (4:ℝ)*t^2) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [t]; ring
  exact lower

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
