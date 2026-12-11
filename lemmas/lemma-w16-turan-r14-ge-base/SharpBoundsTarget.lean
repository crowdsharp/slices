import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete 14-Partite Turán Edges t_14(14n) Lower Bound -/
noncomputable def lemma_w16_turan_r14_ge_base_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → (364 : ℝ) ≤ ((91 : ℝ) * ((n : ℝ) ^ 2))

theorem target_lemma : lemma_w16_turan_r14_ge_base_spec := by
  intro n hn
  let t := (n:ℝ)-2
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : (364:ℝ) ≤ ((91 : ℝ) * ((n : ℝ) ^ 2)) := by
    calc
      (364:ℝ) ≤ 364 + ((364:ℝ)*t^1 + (91:ℝ)*t^2) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [t]; ring
  exact lower

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
