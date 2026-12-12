import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Padé Lower Bound on `log(1 + x)`:
    for all `x ≥ 0`, `C x / (2 + x) ≤ log(1 + x)` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → C * x / (2 + x) ≤ Real.log (1 + x)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2) := by
  intro x hx
  let u := x/(2+x)
  have hd : 0 < 2+x := by positivity
  have hu : 0 ≤ u := div_nonneg hx hd.le
  have hu1 : u < 1 := (div_lt_one hd).2 (by linarith)
  have hD : 0 < 1-u := sub_pos.mpr hu1
  have harg : (1+u)/(1-u)=1+x := by
    field_simp [hD.ne']
    dsimp [u]
    field_simp [hd.ne'] <;> ring
  have h := Real.sum_range_le_log_div hu hu1 1
  rw [harg] at h
  norm_num at h
  have hterm : 2*x/(2+x) = 2*u := by dsimp [u]; ring
  rw [hterm]
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
