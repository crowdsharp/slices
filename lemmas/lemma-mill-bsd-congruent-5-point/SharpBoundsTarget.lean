import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Congruent Number n = 5 Witness Point (-4, 6) & (5, 0) on y² = x³ - 25x
CrowdSharp Structural Lemma `lemma-mill-bsd-congruent-5-point` (Millennium Buildup — `summit-bsd-elliptic`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-bsd-congruent-5-point`. -/
def mill_bsd_congruent_5_point : Prop :=
  ((6 : ℚ) ^ 2 = (-4 : ℚ) ^ 3 - 25 * (-4 : ℚ)) ∧ ((6 : ℚ) ≠ 0)

theorem target_lemma : mill_bsd_congruent_5_point := by
  norm_num [mill_bsd_congruent_5_point]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
