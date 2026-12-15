import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every integer radius `R ≥ 1`, the Gauss circle lattice-point
    error satisfies `|#{ (a,b) ∈ ℤ² : a² + b² ≤ R² } - π R²| ≤ C * R`. -/
def B22GaussCircleElemSqrtBound (C : ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R →
    let N := ((Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)).card
    |(N : ℝ) - Real.pi * (R : ℝ) ^ 2| ≤ C * (R : ℝ)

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

private noncomputable def cornerStrip (i : ℤ) := Ico (i : ℝ) ((i : ℝ) + 1)

private noncomputable def cornerCell (p : ℤ × ℤ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (cornerStrip p.1 ×ˢ cornerStrip p.2)

private theorem floor_of_corner {p : ℤ × ℤ} {z : ℂ} (h : z ∈ cornerCell p) :
    (⌊z.re⌋, ⌊z.im⌋) = p := by
  change (_ ≤ z.re ∧ z.re < _) ∧ (_ ≤ z.im ∧ z.im < _) at h
  exact Prod.ext (Int.floor_eq_iff.mpr h.1) (Int.floor_eq_iff.mpr h.2)

private theorem corner_area (s : Finset (ℤ × ℤ)) :
    volume (⋃ p ∈ s, cornerCell p) = s.card := by
  have meas (p : ℤ × ℤ) : MeasurableSet (cornerStrip p.1 ×ˢ cornerStrip p.2) :=
    measurableSet_Ico.prod measurableSet_Ico
  rw [measure_biUnion_finset (fun i _ j _ h => Set.disjoint_left.mpr (fun z hi hj =>
    h ((floor_of_corner hi).symm.trans (floor_of_corner hj))))
    (fun p _ => (meas p).preimage Complex.measurableEquivRealProd.measurable)]
  have area (p : ℤ × ℤ) : volume (cornerCell p) = 1 := by
    rw [cornerCell, Complex.volume_preserving_equiv_real_prod.measure_preimage (meas p).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, cornerStrip, cornerStrip, Real.volume_Ico, Real.volume_Ico]
    ring_nf
    simp
  simp only [area, Finset.sum_const, nsmul_eq_mul, mul_one]

private def inwardCoord (a : ℤ) := if 0 < a then a - 1 else a

private def inwardPair (p : ℤ × ℤ) := (inwardCoord p.1, inwardCoord p.2)

private theorem inwardCoord_inj {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : inwardCoord a = inwardCoord b) : a = b := by
  unfold inwardCoord at h
  split at h <;> split at h <;> omega

private theorem inward_sq_le {x : ℝ} {a : ℤ} (ha : a ≠ 0)
    (hx : x ∈ cornerStrip (inwardCoord a)) : x ^ 2 ≤ (a : ℝ) ^ 2 := by
  have hb : -|(a : ℝ)| ≤ x ∧ x ≤ |(a : ℝ)| := by
    by_cases hp : 0 < a
    · have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have h0 : (0 : ℝ) ≤ a := by linarith
      simp only [cornerStrip, inwardCoord, ite_eq_left hp, mem_Ico, Int.cast_sub, Int.cast_one] at hx
      rw [abs_of_nonneg h0]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have hn : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
      have h0 : (a : ℝ) ≤ 0 := by linarith
      simp only [cornerStrip, inwardCoord, ite_eq_right hp, mem_Ico] at hx
      rw [abs_of_nonpos h0]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simpa only [sq_abs] using sq_le_sq' hb.1 hb.2

private theorem inward_norm_le {p : ℤ × ℤ} {z : ℂ} (ha : p.1 ≠ 0) (hb : p.2 ≠ 0)
    (hz : z ∈ cornerCell (inwardPair p)) : ‖z‖ ≤ ‖center p‖ := by
  change z.re ∈ cornerStrip (inwardCoord p.1) ∧ z.im ∈ cornerStrip (inwardCoord p.2) at hz
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h1 := Complex.sq_norm z
  have h2 := Complex.sq_norm (center p)
  simp only [Complex.normSq_apply, center] at h1 h2
  change ‖center p‖ ^ 2 = _ at h2
  nlinarith only [h1, h2, inward_sq_le ha hz.1, inward_sq_le hb hz.2]

private theorem interior_card_le_area (s : Finset (ℤ × ℤ)) (r : ℝ) (hr : 0 ≤ r)
    (hn : ∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0) (hd : ∀ p ∈ s, ‖center p‖ ≤ r) :
    (s.card : ℝ) ≤ Real.pi * r ^ 2 := by
  let u := s.image inwardPair
  have hc : u.card = s.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq h
    have hp' := hn p hp
    have hq' := hn q hq
    exact Prod.ext (inwardCoord_inj hp'.1 hq'.1 (congrArg Prod.fst h))
      (inwardCoord_inj hp'.2 hq'.2 (congrArg Prod.snd h))
  have hsub : (⋃ p ∈ u, cornerCell p) ⊆ Metric.closedBall (0 : ℂ) r := by
    intro z hz
    obtain ⟨q, hz⟩ := mem_iUnion.mp hz
    obtain ⟨hq, hz⟩ := mem_iUnion.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hp' := hn p hp
    have hz' := (inward_norm_le hp'.1 hp'.2 hz).trans (hd p hp)
    simpa using hz'
  have hm := measure_mono (μ := volume) hsub
  rw [corner_area, hc, Complex.volume_closedBall] at hm
  have hreal := ENNReal.toReal_mono (by finiteness) hm
  simpa [hr, ENNReal.toReal_ofReal hr, mul_comm] using hreal

private theorem disk_upper_axis (s : Finset (ℤ × ℤ)) (r : ℕ)
    (hbox : s ⊆ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r)
    (hd : ∀ p ∈ s, ‖center p‖ ≤ r) :
    (s.card : ℝ) ≤ Real.pi * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1 := by
  let u := s.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  let X := I.image (fun a => (a, (0 : ℤ)))
  let Y := (I.erase 0).image (fun b => ((0 : ℤ), b))
  have hI : I.card = 2 * r + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have h0 : (0 : ℤ) ∈ I := by simp [I, Finset.mem_Icc]
  have hX : X.card ≤ 2 * r + 1 := Finset.card_image_le.trans_eq hI
  have hY : Y.card ≤ 2 * r := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_erase_of_mem h0, hI]
    omega
  have hcov : s ⊆ u ∪ (X ∪ Y) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (hbox hp)
    simp only [Finset.mem_union]
    by_cases hb0 : b = 0
    · subst b
      exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    · by_cases ha0 : a = 0
      · subst a
        exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hb0, hb⟩, rfl⟩))
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, ha0, hb0⟩)
  have hc0 := Finset.card_le_card hcov
  have hc1 := Finset.card_union_le u (X ∪ Y)
  have hc2 := Finset.card_union_le X Y
  have hc : s.card ≤ u.card + 4 * r + 1 := by omega
  have harea := interior_card_le_area u (r : ℝ) (Nat.cast_nonneg r)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hd p (Finset.mem_filter.mp hp).1)
  have hcr : (s.card : ℝ) ≤ (u.card : ℝ) + 4 * (r : ℝ) + 1 := by exact_mod_cast hc
  linarith only [harea, hcr]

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

theorem target_bound : B22GaussCircleElemSqrtBound (4443 / 1000) := by
  intro r hr
  change |(disk r : ℝ) - Real.pi * (r : ℝ)^2| ≤ _
  by_cases hsmall : r ≤ 2
  · interval_cases r
    · rw [count_1, abs_le]
      norm_num
      constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · rw [count_2, abs_le]
      norm_num
      constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
  let s := (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).filter
    (fun p => p.1^2 + p.2^2 ≤ (r : ℤ)^2)
  have hs (p : ℤ × ℤ) : p ∈ s ↔ ‖center p‖ ≤ (r : ℝ) := by
    rw [← grid_norm p r r (Nat.cast_nonneg _) le_rfl]
    simp only [s, Finset.mem_filter, and_congr_right_iff]
    intro _
    norm_cast
  have hlo := (disk_sandwich s r (by exact_mod_cast hr) hs).1
  have hhi := disk_upper_axis s r
    (fun _ hp => (Finset.mem_filter.mp hp).1) (fun p hp => (hs p).mp hp)
  change |(s.card : ℝ) - Real.pi * (r : ℝ)^2| ≤ _
  have hbig : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
  have hpir := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  rw [abs_le]
  constructor
  · nlinarith only [hlo, hpir, Real.pi_pos]
  · linarith only [hhi, hbig]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
