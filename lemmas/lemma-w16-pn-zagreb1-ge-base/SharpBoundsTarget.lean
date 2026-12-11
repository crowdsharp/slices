import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Path Graph P_n First Zagreb Index M₁(P_n) Lower Bound -/
noncomputable def lemma_w16_pn_zagreb1_ge_base_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (6 : ℝ) ≤ (4 * (n : ℝ) - 6)

theorem target_lemma : lemma_w16_pn_zagreb1_ge_base_spec := by
  intro n hn
  let t := (n:ℝ)-3
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have lower : (6:ℝ) ≤ (4 * (n : ℝ) - 6) := by
    calc
      (6:ℝ) ≤ 6 + ((4:ℝ)*t^1) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [t]; ring
  exact lower

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
