import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Hasse Bound Squared Form: |a_p| ≤ 2√p ⇔ a_p² ≤ 4p
CrowdSharp Structural Lemma `lemma-mill-bsd-hasse-bound-sq` (Millennium Buildup — `summit-bsd-elliptic`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-bsd-hasse-bound-sq`. -/
def mill_bsd_hasse_bound_sq : Prop :=
  ∀ a p : ℝ, 0 ≤ p → (|a| ≤ 2 * Real.sqrt p ↔ a ^ 2 ≤ 4 * p)

theorem target_lemma : mill_bsd_hasse_bound_sq := by
  intro a p hp
  have hroot : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp
  have hnonneg : 0 ≤ 2 * Real.sqrt p := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ (abs_nonneg a) hnonneg, sq_abs]
  rw [mul_pow, hroot]
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
