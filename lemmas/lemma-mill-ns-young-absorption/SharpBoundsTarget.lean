import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Young's ε-Absorption Inequality for Viscous Energy Estimates
CrowdSharp Structural Lemma `lemma-mill-ns-young-absorption` (Millennium Buildup — `summit-millennium-navier-stokes-3d`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-ns-young-absorption`. -/
def mill_ns_young_absorption : Prop :=
  ∀ a b ε : ℝ, 0 < ε → a * b ≤ a ^ 2 / (2 * ε) + ε * b ^ 2 / 2

theorem target_lemma : mill_ns_young_absorption := by
  intro a b ε hε
  have hden : 0 < 2 * ε := mul_pos (by norm_num) hε
  have hb : ε * b ^ 2 / 2 = (ε * b) ^ 2 / (2 * ε) := by
    field_simp [ne_of_gt hε] <;> ring
  rw [hb, ← add_div]
  exact (le_div_iff₀ hden).2 (by nlinarith only [sq_nonneg (a - ε * b)])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
