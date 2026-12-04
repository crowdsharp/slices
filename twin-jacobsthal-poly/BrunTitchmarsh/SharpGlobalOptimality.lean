import BrunTitchmarsh.SharpGlobalBounds
import BrunTitchmarsh.SharpShiftInfimum

/-! Exact unrestricted infima and optimal constants. Uniqueness of the
limiting global cluster is a separate assertion not proved here. -/
namespace BrunTitchmarsh

theorem global_shift_infimum_eq : sharpShiftInfimum 0 = globalSharpConstant :=
  global_infimum_eq_of_candidate_bound (fun _ _ hx hy => primeCounting_global_sharp hx.le hy)

theorem shifted_infimum_eq_of_twin {p : ℕ} {x₀ : ℝ}
    (hp : p.Prime) (hp2 : (p + 2).Prime) (h5 : 5 ≤ x₀) (hx₀ : x₀ < p) :
    sharpShiftInfimum x₀ = twinSharpConstant :=
  shifted_infimum_eq_of_twin_bound hp hp2 hx₀
    (fun _ _ _ hx hy => primeCounting_twin_sharp (h5.trans hx) hy)

theorem shifted13_infimum_eq : sharpShiftInfimum 13 = twinSharpConstant :=
  shifted_infimum_eq_of_twin (p := 17) (by decide) (by decide) (by norm_num) (by norm_num)

theorem shifted5_infimum_eq : sharpShiftInfimum 5 = twinSharpConstant :=
  shifted_infimum_eq_of_twin (p := 17) (by decide) (by decide) (by norm_num) (by norm_num)

theorem global_effectiveShift_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 1 < y) :
    globalSharpConstant < primeEffectiveShift x y :=
  primeEffectiveShift_gt_of_bound hy globalSharpConstant_pos.le globalSharpConstant_le_two
    (primeCounting_global_sharp hx hy)

theorem twin_effectiveShift_strict {x y : ℝ} (hx : 5 ≤ x) (hy : 1 < y) :
    twinSharpConstant < primeEffectiveShift x y :=
  primeEffectiveShift_gt_of_bound hy twinSharpConstant_pos.le twinSharpConstant_le_two
    (primeCounting_twin_sharp hx hy)

theorem global_uniform_bound_iff {C : ℝ} (hC : 0 ≤ C) :
    (∀ x y : ℝ, 0 < x → 1 < y → intervalPrimeCount x y < 2 * y / (Real.log y + C)) ↔
      C ≤ globalSharpConstant := by
  constructor
  · exact global_uniform_shift_le_candidate
  · intro hle x y hx hy
    apply primeCounting_weaken_shift (by linarith) _ hle (primeCounting_global_sharp hx.le hy)
    have hlog := Real.log_pos hy
    linarith

theorem shifted13_uniform_bound_iff {C : ℝ} (hC : 0 ≤ C) :
    (∀ x y : ℝ, 13 ≤ x → 1 < y → intervalPrimeCount x y < 2 * y / (Real.log y + C)) ↔
      C ≤ twinSharpConstant := by
  constructor
  · exact shifted13_uniform_shift_le_candidate
  · intro hle x y hx hy
    apply primeCounting_weaken_shift (by linarith) _ hle (primeCounting_shifted13_sharp hx hy)
    have hlog := Real.log_pos hy
    linarith

end BrunTitchmarsh
