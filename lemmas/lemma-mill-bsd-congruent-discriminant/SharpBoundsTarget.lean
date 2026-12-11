import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

/-!
# Smoothness of Congruent Number Curve y² = x³ - n²x (Δ = 64 n⁶ ≠ 0)
CrowdSharp Structural Lemma `lemma-mill-bsd-congruent-discriminant` (Millennium Buildup — `summit-bsd-elliptic`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-bsd-congruent-discriminant`. -/
def mill_bsd_congruent_discriminant : Prop :=
  ∀ n : ℤ, n ≠ 0 → 64 * n ^ 6 ≠ 0

theorem target_lemma : mill_bsd_congruent_discriminant := by
  intro n hn
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
