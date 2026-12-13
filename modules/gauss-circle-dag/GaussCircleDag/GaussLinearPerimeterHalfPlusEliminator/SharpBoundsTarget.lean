import GaussCircleDag.Specs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

open Classical

namespace GaussCircleDag.GaussLinearPerimeterHalfPlusEliminator

-- Cell and ball estimates adapted from CrazyChao's CrowdSharp record #4578.
open MeasureTheory Set
private def center (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩
private noncomputable def strip (i : ℤ) := Ico ((i:ℝ)-1/2) ((i:ℝ)+1/2)
private noncomputable def cell (p : ℤ × ℤ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (strip p.1 ×ˢ strip p.2)
private noncomputable def nearest (z : ℂ) : ℤ × ℤ := (⌊z.re+1/2⌋, ⌊z.im+1/2⌋)

private theorem in_cell (p : ℤ × ℤ) (z : ℂ) : z ∈ cell p ↔ nearest z = p := by
  change (_ ≤ z.re ∧ z.re < _) ∧ (_ ≤ z.im ∧ z.im < _) ↔ (_,_) = p
  rw [Prod.ext_iff]
  change _ ↔ ⌊z.re+1/2⌋ = p.1 ∧ ⌊z.im+1/2⌋ = p.2
  rw [Int.floor_eq_iff, Int.floor_eq_iff]
  grind

private theorem area_cells (s : Finset (ℤ × ℤ)) :
    volume (⋃ p ∈ s, cell p) = s.card := by
  have meas (p : ℤ × ℤ) : MeasurableSet (strip p.1 ×ˢ strip p.2) :=
    measurableSet_Ico.prod measurableSet_Ico
  rw [measure_biUnion_finset (fun i _ j _ h => Set.disjoint_left.mpr (fun z hi hj =>
    h (((in_cell i z).mp hi).symm.trans ((in_cell j z).mp hj))))
    (fun p _ => (meas p).preimage Complex.measurableEquivRealProd.measurable)]
  have area (p : ℤ × ℤ) : volume (cell p) = 1 := by
    rw [cell, Complex.volume_preserving_equiv_real_prod.measure_preimage (meas p).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, strip, strip, Real.volume_Ico, Real.volume_Ico]
    ring_nf
    simp
  simp only [area, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem delta_le {p : ℤ × ℤ} {z : ℂ} (h : z ∈ cell p) :
    ‖z - center p‖ ≤ 0.707107 := by
  change (_ ≤ z.re ∧ z.re < _) ∧ (_ ≤ z.im ∧ z.im < _) at h
  have bound (a b : ℝ) (h : b-1/2 ≤ a ∧ a < b+1/2) : (a-b)^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.le)]
  have e := Complex.sq_norm (z-center p)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, center] at e
  change ‖z-center p‖^2 = _ at e
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  nlinarith only [bound _ _ h.1, bound _ _ h.2, e]

private theorem disk_sandwich (s : Finset (ℤ × ℤ)) (r : ℝ) (hr : 1 ≤ r)
    (hs : ∀ p, p ∈ s ↔ ‖center p‖ ≤ r) :
    Real.pi * (r - 0.707107)^2 ≤ (s.card:ℝ) ∧
      (s.card:ℝ) ≤ Real.pi * (r + 0.707107)^2 := by
  have inner : Metric.closedBall (0:ℂ) (r-0.707107) ⊆ ⋃ p ∈ s, cell p := by
    intro z hz
    have hz' : ‖z‖ ≤ r-0.707107 := by simpa using hz
    let p := nearest z
    have hc : z ∈ cell p := (in_cell p z).mpr rfl
    have hp := delta_le hc
    rw [norm_sub_rev] at hp
    exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨(hs p).mpr
      (by linarith only [hp,hz',norm_le_norm_sub_add (center p) z]), hc⟩⟩
  have outer : (⋃ p ∈ s, cell p) ⊆ Metric.closedBall (0:ℂ) (r+0.707107) := by
    intro z hz
    obtain ⟨p,hz⟩ := mem_iUnion.mp hz
    obtain ⟨hp,hz⟩ := mem_iUnion.mp hz
    have h := delta_le hz
    have hp' := (hs p).mp hp
    have : ‖z‖ ≤ r+0.707107 := by linarith only [h,hp',norm_le_norm_sub_add z (center p)]
    simpa using this
  have h₁ := measure_mono (μ := volume) inner
  have h₂ := measure_mono (μ := volume) outer
  rw [area_cells, Complex.volume_closedBall] at h₁ h₂
  have H := ENNReal.toReal_mono (by finiteness) h₁
  have K := ENNReal.toReal_mono (by finiteness) h₂
  have hm : 0 ≤ r-0.707107 := by linarith
  have hp : 0 ≤ r+0.707107 := by linarith
  simpa [ENNReal.toReal_ofReal hm, ENNReal.toReal_ofReal hp, mul_comm] using And.intro H K

private theorem grid_norm (p : ℤ × ℤ) (m : ℕ) (r : ℝ) (hr : 0 ≤ r) (hm : r ≤ m) :
    ((p ∈ Finset.Icc (-(m:ℤ)) m ×ˢ Finset.Icc (-(m:ℤ)) m) ∧
      (p.1:ℝ)^2 + (p.2:ℝ)^2 ≤ r^2) ↔ ‖center p‖ ≤ r := by
  have e := Complex.sq_norm (center p)
  simp only [center, Complex.normSq_apply] at e
  change ‖center p‖^2 = _ at e
  have hnorm := norm_nonneg (center p)
  constructor
  · rintro ⟨_,h⟩
    apply (sq_le_sq₀ hnorm hr).mp
    nlinarith only [e,h]
  · intro h
    have sqle := sq_le_sq' (by linarith : -r ≤ ‖center p‖) h
    have coord (a b : ℤ) (hab : (a:ℝ)^2+(b:ℝ)^2 ≤ r^2) : a ∈ Finset.Icc (-(m:ℤ)) m := by
      have g : (a:ℝ)^2 ≤ r^2 := by nlinarith [sq_nonneg (b:ℝ)]
      have d := (sq_le_sq₀ (abs_nonneg (a:ℝ)) hr).mp (by simpa using g)
      have bounds := abs_le.mp (d.trans hm)
      exact Finset.mem_Icc.mpr (by exact_mod_cast bounds)
    have hp : (p.1:ℝ)^2+(p.2:ℝ)^2 ≤ r^2 := by nlinarith only [sqle,e]
    exact ⟨Finset.mem_product.mpr ⟨coord _ _ hp,coord p.2 p.1 (by linarith only [hp])⟩, hp⟩

theorem gauss_linear_perimeter_ok : Specs.GaussLinearPerimeterHalfPlusEliminatorSpec := by
  refine ⟨8, by norm_num, fun ε hε R hr => ?_⟩
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have h0 : (0 : ℝ) ≤ R := by positivity
  let disk := ((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2))
  have hDisc (p : ℤ × ℤ) : p ∈ disk ↔ ‖center p‖ ≤ R := by
    rw [show p ∈ disk ↔ _ from Finset.mem_filter]
    rw [← grid_norm p R (R : ℝ) h0 le_rfl]
    exact_mod_cast (Iff.rfl :
      (p ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ) ∧
        p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2) ↔ _)
  obtain ⟨hLow, hHigh⟩ := disk_sandwich disk (R : ℝ) hR hDisc
  have hPi : 0 ≤ Real.pi := Real.pi_pos.le
  have hUpDelta : Real.pi * ((R : ℝ) + 0.707107)^2 - Real.pi * (R : ℝ)^2 ≤ 8 * (R : ℝ) := by
    rw [← mul_sub]
    have h : ((R : ℝ) + 0.707107)^2 - (R : ℝ)^2 ≤ 2 * (R : ℝ) := by nlinarith
    exact (mul_le_mul_of_nonneg_left h hPi).trans (by nlinarith [Real.pi_lt_four])
  have hLowDelta : Real.pi * (R : ℝ)^2 - Real.pi * ((R : ℝ) - 0.707107)^2 ≤ 8 * (R : ℝ) := by
    rw [← mul_sub]
    have h : (R : ℝ)^2 - ((R : ℝ) - 0.707107)^2 ≤ 2 * (R : ℝ) := by nlinarith
    exact (mul_le_mul_of_nonneg_left h hPi).trans (by nlinarith [Real.pi_lt_four])
  have hAbs : |(disk.card : ℝ) - Real.pi * (R : ℝ)^2| ≤ 8 * (R : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hLow, hHigh, hUpDelta, hLowDelta]
  have hPow : (R : ℝ) ≤ (R : ℝ) ^ (1 / 2 + ε) := calc
    _ = (R : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  exact hAbs.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))
end GaussCircleDag.GaussLinearPerimeterHalfPlusEliminator
