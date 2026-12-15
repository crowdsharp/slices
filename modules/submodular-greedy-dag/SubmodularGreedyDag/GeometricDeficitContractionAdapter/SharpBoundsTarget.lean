import SubmodularGreedyDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SubmodularGreedyDag.GeometricDeficitContractionAdapter


theorem geometric_deficit_contr_ok : SubmodularGreedyDag.Specs.GeometricDeficitContractionAdapterSpec := by
  intro k V g hk _ hzero hstep
  have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < (k : ℝ) := by linarith
  let r : ℝ := 1 - 1 / (k : ℝ)
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hk₀).mpr (by simpa using hk₁))
  have hrk : (k : ℝ) * r = (k : ℝ) - 1 := by
    dsimp only [r]
    field_simp [hk₀.ne']
  have step (t : ℕ) (ht : t < k) : V - g (t + 1) ≤ r * (V - g t) := by
    apply le_of_mul_le_mul_left _ hk₀
    rw [← mul_assoc, hrk]
    nlinarith only [hstep t ht]
  have bound (t : ℕ) (ht : t ≤ k) : V - g t ≤ r ^ t * V := by
    induction t with
    | zero => simp [hzero]
    | succ t ih =>
      calc
        _ ≤ r * (V - g t) := step t (by omega)
        _ ≤ r * (r ^ t * V) := mul_le_mul_of_nonneg_left (ih (by omega)) hr
        _ = _ := by rw [pow_succ]; ac_rfl
  have h := bound k le_rfl
  change (1 - r ^ k) * V ≤ g k
  linarith only [h]

end SubmodularGreedyDag.GeometricDeficitContractionAdapter
