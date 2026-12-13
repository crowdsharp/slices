import HallsGapIntDag.Specs

open scoped Classical

namespace HallsGapIntDag.BoundedIntCubeRangePositivityAdapter


theorem bounded_x0_int_hall_ok : HallsGapIntDag.Specs.BoundedIntCubeRangePositivityAdapterSpec := by
  intro X₀ ε hX _ hε
  let e : ℝ := 1 / 2 - ε
  have he : 0 < e := by dsimp [e]; linarith
  have hXr : (1 : ℝ) ≤ X₀ := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X₀ := by linarith
  let a := (X₀ : ℝ) ^ e
  have ha : 0 < a := Real.rpow_pos_of_pos hXpos e
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  intro x y hx hle hne
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast (show 0 ≤ x by omega)
  have hPow : (x : ℝ) ^ e ≤ a := Real.rpow_le_rpow hxR (by exact_mod_cast hle) he.le
  have hInt : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := by
    have hh : (0 : ℤ) < |x ^ 3 - y ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    omega
  have hGap : (1 : ℝ) ≤ |(x : ℝ) ^ 3 - (y : ℝ) ^ 2| := by exact_mod_cast hInt
  change a⁻¹ * (x : ℝ) ^ e ≤ _
  calc
    _ ≤ a⁻¹ * a := mul_le_mul_of_nonneg_left hPow (inv_nonneg.mpr ha.le)
    _ = 1 := inv_mul_cancel₀ ha.ne'
    _ ≤ _ := hGap

end HallsGapIntDag.BoundedIntCubeRangePositivityAdapter
