import ChernoffKlTailDag.Specs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChernoffKlTailDag.BinaryKlQuadraticHoeffdingWitness

private noncomputable def deficit (p x : ℝ) : ℝ :=
  x * (Real.log x - Real.log p) + (1 - x) * (Real.log (1 - x) - Real.log (1 - p)) -
    2 * (x - p) ^ 2

private noncomputable def slope (p x : ℝ) : ℝ :=
  Real.log x - Real.log p - (Real.log (1 - x) - Real.log (1 - p)) - 4 * (x - p)

private theorem deriv_slope (p x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (slope p) (x⁻¹ + (1 - x)⁻¹ - 4) x := by
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa [id, sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
  have hlog := (Real.hasDerivAt_log hx.ne').sub_const (Real.log p)
  have hlog' := (hsub.log (sub_ne_zero.mpr hx₁.ne.symm)).sub_const (Real.log (1 - p))
  have hlin := ((hasDerivAt_id x).sub_const p).const_mul (4 : ℝ)
  convert (hlog.sub hlog').sub hlin using 1
  · funext t; rfl
  · ring

private theorem deriv_deficit (p x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (deficit p) (slope p x) x := by
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa [id, sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
  have hpos : 0 < 1 - x := sub_pos.mpr hx₁
  have hlog := (Real.hasDerivAt_log hx.ne').sub_const (Real.log p)
  have hlog' := (hsub.log hpos.ne').sub_const (Real.log (1 - p))
  have hsq := (((hasDerivAt_id x).sub_const p).pow 2).const_mul (2 : ℝ)
  convert (((hasDerivAt_id x).mul hlog).add (hsub.mul hlog')).sub hsq using 1
  · funext t; rfl
  · unfold slope
    dsimp
    field_simp [hx.ne', hpos.ne'] <;> ring

theorem binary_kl_hoeffding_ok : Specs.BinaryKlQuadraticHoeffdingWitnessSpec := by
  intro p a hp hpa ha
  have hp₁ : p < 1 := hpa.trans_lt ha
  have hx (x : ℝ) (h : x ∈ Set.Icc p a) : 0 < x ∧ x < 1 :=
    ⟨hp.trans_le h.1, h.2.trans_lt ha⟩
  have hslope : MonotoneOn (slope p) (Set.Icc p a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x h => (deriv_slope p x (hx x h).1 (hx x h).2).continuousAt.continuousWithinAt
    · intro x h
      have ⟨hx₀, hx₁⟩ := hx x (interior_subset h)
      exact (deriv_slope p x hx₀ hx₁).differentiableAt.differentiableWithinAt
    · intro x h
      have ⟨hx₀, hx₁⟩ := hx x (interior_subset h)
      rw [(deriv_slope p x hx₀ hx₁).deriv]
      have ht : 0 < 1 - x := sub_pos.mpr hx₁
      have hprod : 0 < x * (1 - x) := mul_pos hx₀ ht
      apply (mul_le_mul_iff_of_pos_right hprod).mp
      field_simp [hx₀.ne', ht.ne']
      nlinarith only [sq_nonneg (2 * x - 1)]
  have hmemP : p ∈ Set.Icc p a := ⟨le_rfl, hpa⟩
  have hmemA : a ∈ Set.Icc p a := ⟨hpa, le_rfl⟩
  have hdeficit : MonotoneOn (deficit p) (Set.Icc p a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x h => (deriv_deficit p x (hx x h).1 (hx x h).2).continuousAt.continuousWithinAt
    · intro x h
      have hx' := interior_subset h
      exact (deriv_deficit p x (hx x hx').1 (hx x hx').2).differentiableAt.differentiableWithinAt
    · intro x h
      have hx' := interior_subset h
      rw [(deriv_deficit p x (hx x hx').1 (hx x hx').2).deriv]
      have hs := hslope hmemP hx' hx'.1
      simpa [slope] using hs
  have h := hdeficit hmemP hmemA hpa
  simp [deficit] at h
  rw [Real.log_div (hp.trans_le hpa).ne' hp.ne',
      Real.log_div (sub_pos.mpr ha).ne' (sub_pos.mpr hp₁).ne']
  linarith only [h]

end ChernoffKlTailDag.BinaryKlQuadraticHoeffdingWitness

#print axioms ChernoffKlTailDag.BinaryKlQuadraticHoeffdingWitness.binary_kl_hoeffding_ok
