import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

/-!
# Lie Algebra Dimension of su(N): dim su(2) = 3 and dim su(3) = 8
CrowdSharp Structural Lemma `lemma-mill-ym-sun-lie-dim` (Millennium Buildup — `summit-millennium-yang-mills-mass-gap`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-ym-sun-lie-dim`. -/
def mill_ym_sun_lie_dim : Prop :=
  (2 ^ 2 - 1 = 3) ∧ (3 ^ 2 - 1 = 8) ∧ (∀ N : ℕ, N ≥ 2 → N ^ 2 - 1 ≥ 3)

theorem target_lemma : mill_ym_sun_lie_dim := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro N hN
  have h := Nat.pow_le_pow_left hN 2
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
