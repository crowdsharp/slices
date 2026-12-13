import WeakHallGapDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace WeakHallGapDag.FiniteCubeRangePositivityAdapter


theorem finite_x0_hall_pos_ok : WeakHallGapDag.Specs.FiniteCubeRangePositivityAdapterSpec := by
  intro X ε hX _ hε
  let t : ℝ := 1/2 - ε
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hpow : 0 < (X : ℝ)^t := Real.rpow_pos_of_pos hX' _
  refine ⟨((X : ℝ)^t)⁻¹, inv_pos.mpr hpow, ?_⟩
  intro x y _ hx hneq
  have he : (x : ℤ)^3 ≠ (y : ℤ)^2 := by exact_mod_cast hneq
  have hdiff : 1 ≤ Int.natAbs ((x : ℤ)^3 - (y : ℤ)^2) :=
    Nat.pos_of_ne_zero (fun h => he (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)))
  have hmono : (x : ℝ)^t ≤ (X : ℝ)^t :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hx) ht
  change ((X : ℝ)^t)⁻¹ * (x : ℝ)^t ≤ _
  calc
    _ ≤ ((X : ℝ)^t)⁻¹ * (X : ℝ)^t := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpow.le)
    _ = 1 := inv_mul_cancel₀ hpow.ne'
    _ ≤ _ := by exact_mod_cast hdiff

end WeakHallGapDag.FiniteCubeRangePositivityAdapter
