/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22GaussCircleElemSqrtBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22GaussCircleElemSqrtBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b22-gauss-circle-elem-sqrt/ (exclude .lake/) -/

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every integer radius `R ≥ 1`, the Gauss circle lattice-point
    error satisfies `|#{ (a,b) ∈ ℤ² : a² + b² ≤ R² } - π R²| ≤ C * R`. -/
def B22GaussCircleElemSqrtBound (C : ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R →
    let N := ((Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)).card
    |(N : ℝ) - Real.pi * (R : ℝ) ^ 2| ≤ C * (R : ℝ)

end SharpBounds

namespace SharpBounds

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

-- Stage 1 finite disk bound, included for standalone checking.
private def disk (r : ℕ) :=
  ((Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (r : ℤ) ^ 2)).card

private theorem disk_rows (r : ℕ) : disk r =
    ∑ x ∈ Finset.Icc (-(r : ℤ)) r, ∑ y ∈ Finset.Icc (-(r : ℤ)) r,
      if x^2+y^2 ≤ (r : ℤ)^2 then 1 else 0 := by
  rw [disk, Finset.card_filter, Finset.sum_product]

private theorem count_1 : disk 1 = 5 := by
  rw [disk_rows]
  decide

private theorem count_2 : disk 2 = 13 := by
  rw [disk_rows]
  decide

private theorem count_3 : disk 3 = 29 := by
  rw [disk_rows]
  decide

private theorem count_4 : disk 4 = 49 := by
  rw [disk_rows]
  decide

private theorem count_5 : disk 5 = 81 := by
  rw [disk_rows]
  decide

private theorem count_6 : disk 6 = 113 := by
  rw [disk_rows]
  decide

private theorem count_7 : disk 7 = 149 := by
  rw [disk_rows]
  decide

private theorem count_8 : disk 8 = 197 := by
  rw [disk_rows]
  decide

private theorem count_9 : disk 9 = 253 := by
  rw [disk_rows]
  decide

private theorem count_10 : disk 10 = 317 := by
  rw [disk_rows]
  decide

private theorem count_11 : disk 11 = 377 := by
  rw [disk_rows]
  decide

private theorem count_12 : disk 12 = 441 := by
  rw [disk_rows]
  decide

private theorem count_13 : disk 13 = 529 := by
  rw [disk_rows]
  decide

private theorem count_14 : disk 14 = 613 := by
  rw [disk_rows]
  decide

private theorem count_15 : disk 15 = 709 := by
  rw [disk_rows]
  decide

private theorem count_16 : disk 16 = 797 := by
  rw [disk_rows]
  decide

private theorem count_17 : disk 17 = 901 := by
  rw [disk_rows]
  decide

private theorem count_18 : disk 18 = 1009 := by
  rw [disk_rows]
  decide

private theorem count_19 : disk 19 = 1129 := by
  rw [disk_rows]
  decide

private theorem count_20 : disk 20 = 1257 := by
  rw [disk_rows]
  decide

private theorem count_21 : disk 21 = 1373 := by
  rw [disk_rows]
  decide

private theorem count_22 : disk 22 = 1517 := by
  rw [disk_rows]
  decide

private theorem count_23 : disk 23 = 1653 := by
  rw [disk_rows]
  decide

private theorem count_24 : disk 24 = 1793 := by
  rw [disk_rows]
  decide

private theorem count_25 : disk 25 = 1961 := by
  rw [disk_rows]
  decide

private theorem count_26 : disk 26 = 2121 := by
  rw [disk_rows]
  decide

private theorem count_27 : disk 27 = 2289 := by
  rw [disk_rows]
  decide

private theorem count_28 : disk 28 = 2453 := by
  rw [disk_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_29 : disk 29 = 2629 := by
  rw [disk_rows]
  decide

set_option maxRecDepth 4000 in
private theorem count_30 : disk 30 = 2821 := by
  rw [disk_rows]
  decide

private theorem finite_bound : ∀ r : ℕ, 1 ≤ r ∧ r ≤ 30 → |(disk r:ℝ) - Real.pi*(r:ℝ)^2| ≤ (185840734641020676154/100000000000000000000) * r := by
  intro r ⟨hr,hr'⟩
  change |(disk r : ℝ) - Real.pi * (r:ℝ)^2| ≤ _ * r
  interval_cases r <;> first
    | rw [count_1]
    | rw [count_2]
    | rw [count_3]
    | rw [count_4]
    | rw [count_5]
    | rw [count_6]
    | rw [count_7]
    | rw [count_8]
    | rw [count_9]
    | rw [count_10]
    | rw [count_11]
    | rw [count_12]
    | rw [count_13]
    | rw [count_14]
    | rw [count_15]
    | rw [count_16]
    | rw [count_17]
    | rw [count_18]
    | rw [count_19]
    | rw [count_20]
    | rw [count_21]
    | rw [count_22]
    | rw [count_23]
    | rw [count_24]
    | rw [count_25]
    | rw [count_26]
    | rw [count_27]
    | rw [count_28]
    | rw [count_29]
    | rw [count_30]
  all_goals
    rw [abs_le]
    norm_num
    constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]


theorem target_bound : B22GaussCircleElemSqrtBound (4494/1000) := by
  intro r hr
  change |(disk r:ℝ) - Real.pi*(r:ℝ)^2| ≤ _
  by_cases hsmall : r ≤ 30
  · exact (finite_bound r ⟨hr,hsmall⟩).trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg r))
  let s := (Finset.Icc (-(r:ℤ)) r ×ˢ Finset.Icc (-(r:ℤ)) r).filter
    (fun p => p.1^2+p.2^2 ≤ (r:ℤ)^2)
  have hs (p : ℤ × ℤ) : p ∈ s ↔ ‖center p‖ ≤ (r:ℝ) := by
    rw [← grid_norm p r r (Nat.cast_nonneg _) le_rfl]
    simp only [s, Finset.mem_filter, and_congr_right_iff]
    intro _
    norm_cast
  have ⟨lo,hi⟩ := disk_sandwich s r (by exact_mod_cast hr) hs
  change |(s.card:ℝ) - Real.pi*(r:ℝ)^2| ≤ _
  have large : (31:ℝ) ≤ r := by exact_mod_cast (show 31 ≤ r by omega)
  have pib := Real.pi_lt_d6.le
  have pir := mul_le_mul_of_nonneg_right pib (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  rw [abs_le]
  constructor <;> nlinarith only [lo,hi,large,pib,pir,Real.pi_pos]

end SharpBounds
set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
