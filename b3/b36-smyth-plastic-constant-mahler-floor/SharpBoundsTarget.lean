import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Smyth's Minimal Non-Reciprocal Mahler Measure Plastic Constant θ₀ ≥ C (θ₀³ − θ₀ − 1 = 0) (`forall x > 0, x^3 - x - 1 = 0 -> x >= C  (Smyth constant theta_0 = 1.324717957...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x ∧ x ^ 3 - x - 1 = 0 → C ≤ x

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (662358978622373/500000000000000) := by
  intro x ⟨hx,he⟩
  have hx1 : 1 ≤ x := by
    by_contra! ht
    have p := mul_le_mul_of_nonneg_left (show x*x ≤ 1*1 from mul_self_le_mul_self hx.le ht.le) hx.le
    nlinarith only [p,he]
  by_contra! hlt
  have hd : 0 < ((662358978622373/500000000000000:ℝ)-x)*(x^2+(662358978622373/500000000000000:ℝ)*x+(662358978622373/500000000000000:ℝ)^2-1) := by
    apply mul_pos (sub_pos.mpr hlt)
    nlinarith only [sq_nonneg x,hx1]
  nlinarith only [hd,he]
end SharpBounds

#print axioms SharpBounds.target_bound
