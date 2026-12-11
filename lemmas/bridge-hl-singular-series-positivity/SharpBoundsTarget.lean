import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Every local factor of the Hardy–Littlewood singular series is strictly positive when ν_H(p) < p. -/
def bridge_hl_local_factor_pos_spec : Prop :=
  ∀ (p ν k : ℕ), Nat.Prime p → ν < p →
    0 < (1 - (ν : ℝ) / (p : ℝ)) / ((1 - (1 : ℝ) / (p : ℝ)) ^ k)

theorem target_lemma : bridge_hl_local_factor_pos_spec := by
  intro p v k hp hv
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  apply div_pos
  · exact sub_pos.mpr ((div_lt_one hp').mpr (by exact_mod_cast hv))
  · exact pow_pos (sub_pos.mpr ((div_lt_one hp').mpr (by exact_mod_cast hp.one_lt))) _

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
