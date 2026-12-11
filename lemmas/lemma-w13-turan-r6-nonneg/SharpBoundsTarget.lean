import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete 6-Partite Turán Edges t₆(6n) Nonnegativity -/
noncomputable def lemma_w13_turan_r6_nonneg_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 0 ≤ (15 * ((n : ℝ) ^ 2))

theorem target_lemma : lemma_w13_turan_r6_nonneg_spec := by
  intro n hn
  let t := (n:ℝ)-3
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : (135:ℝ) ≤ (15 * ((n : ℝ) ^ 2)) := by
    calc
      (135:ℝ) ≤ 135 + ((90:ℝ)*t^1 + (15:ℝ)*t^2) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [t]; ring
  linarith only [lower]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
