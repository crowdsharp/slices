import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete 16-Partite Turán Edges t_16(16n) ≥ 0 -/
noncomputable def lemma_w16_turan_r16_nonneg_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 ≤ ((120 : ℝ) * ((n : ℝ) ^ 2))

theorem target_lemma : lemma_w16_turan_r16_nonneg_spec := by
  intro n hn
  let t := (n:ℝ)-2
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : (480:ℝ) ≤ ((120 : ℝ) * ((n : ℝ) ^ 2)) := by
    calc
      (480:ℝ) ≤ 480 + ((480:ℝ)*t^1 + (120:ℝ)*t^2) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [t]; ring
  linarith only [lower]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
