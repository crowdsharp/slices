import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

/-!
# Minimal Rank-1 Elliptic Curve 37a1 (y² + y = x³ - x) Non-Torsion Generator (0, 0)
CrowdSharp Structural Lemma `lemma-mill-bsd-curve-37a1-witness` (Millennium Buildup — `summit-bsd-elliptic`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-bsd-curve-37a1-witness`. -/
def mill_bsd_curve_37a1_witness : Prop :=
  ((0 : ℤ) ^ 2 + 0 = 0 ^ 3 - 0) ∧ ((-1 : ℤ) ^ 2 + (-1) = 1 ^ 3 - 1) ∧ ((37 : ℤ) ≠ 0)

theorem target_lemma : mill_bsd_curve_37a1_witness := by
  norm_num [mill_bsd_curve_37a1_witness]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
