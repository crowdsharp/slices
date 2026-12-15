import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `x ≥ 1`, the sum of `r₂(n)` (lattice points on
    `a² + b² = n`) satisfies `|∑_{n ≤ x} r₂(n) - π x| ≤ C * √x`. -/
def B22GaussCircleJacobiR2AvgBound (C : ℝ) : Prop :=
  ∀ x : ℕ, 1 ≤ x →
    let R := Nat.sqrt x + 1
    let N := ((Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (x : ℤ))).card
    |(N : ℝ) - Real.pi * (x : ℝ)| ≤ C * Real.sqrt (x : ℝ)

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

private def box (x : ℕ) :=
  let m := x.sqrt + 1
  (Finset.Icc (-(m:ℤ)) m ×ˢ Finset.Icc (-(m:ℤ)) m).filter
    (fun p => p.1^2+p.2^2 ≤ (x:ℤ))

private def rows (x : ℕ) : ℕ :=
  let m := x.sqrt + 1
  ∑ a ∈ Finset.Icc (-(m:ℤ)) m, ∑ b ∈ Finset.Icc (-(m:ℤ)) m,
    if a^2+b^2 ≤ (x:ℤ) then 1 else 0

private theorem rows_eq (x : ℕ) : (box x).card = rows x := by
  unfold box rows
  rw [Finset.card_filter, Finset.sum_product]

private def cert (x : ℕ) : Prop :=
  10000 * rows x ≤ 31415*x + 44430*x.sqrt ∧ 31416*x ≤ 10000*rows x + 44430*x.sqrt
private instance (x : ℕ) : Decidable (cert x) := by unfold cert; infer_instance

private theorem batch_0 : ∀ i : Fin 10, cert (1+10*0+i.val) := by decide +kernel
private theorem batch_1 : ∀ i : Fin 10, cert (1+10*1+i.val) := by decide +kernel
private theorem batch_2 : ∀ i : Fin 10, cert (1+10*2+i.val) := by decide +kernel
private theorem batch_3 : ∀ i : Fin 10, cert (1+10*3+i.val) := by decide +kernel
private theorem batch_4 : ∀ i : Fin 10, cert (1+10*4+i.val) := by decide +kernel
private theorem batch_5 : ∀ i : Fin 10, cert (1+10*5+i.val) := by decide +kernel
private theorem batch_6 : ∀ i : Fin 10, cert (1+10*6+i.val) := by decide +kernel
private theorem batch_7 : ∀ i : Fin 10, cert (1+10*7+i.val) := by decide +kernel
private theorem batch_8 : ∀ i : Fin 10, cert (1+10*8+i.val) := by decide +kernel
private theorem batch_9 : ∀ i : Fin 10, cert (1+10*9+i.val) := by decide +kernel

private theorem small_cert {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 100) : cert x := by
  let q := (x-1)/10
  let i : Fin 10 := ⟨(x-1)%10, Nat.mod_lt _ (by decide)⟩
  have hq : q ≤ 9 := by dsimp [q]; omega
  have he : x = 1+10*q+i.val := by dsimp [q,i]; omega
  rw [he]
  interval_cases q
  · exact batch_0 i
  · exact batch_1 i
  · exact batch_2 i
  · exact batch_3 i
  · exact batch_4 i
  · exact batch_5 i
  · exact batch_6 i
  · exact batch_7 i
  · exact batch_8 i
  · exact batch_9 i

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

private theorem disk_upper_axis (s : Finset (ℤ × ℤ)) (r : ℕ) (radius : ℝ) (h_radius : 0 ≤ radius)
    (hbox : s ⊆ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r)
    (hd : ∀ p ∈ s, ‖center p‖ ≤ radius) :
    (s.card : ℝ) ≤ Real.pi * radius ^ 2 + 4 * (r : ℝ) + 1 := by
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
  have harea := interior_card_le_area u radius h_radius
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hd p (Finset.mem_filter.mp hp).1)
  have hcr : (s.card : ℝ) ≤ (u.card : ℝ) + 4 * (r : ℝ) + 1 := by exact_mod_cast hc
  linarith only [harea, hcr]

theorem target_bound : B22GaussCircleJacobiR2AvgBound (4443 / 1000) := by
  intro x hx
  change |((box x).card : ℝ) - Real.pi * x| ≤ _
  let r := Real.sqrt (x : ℝ)
  have sqr : r ^ 2 = x := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr : 1 ≤ r := (Real.one_le_sqrt).mpr (by exact_mod_cast hx)
  have hr0 : 0 ≤ r := by linarith
  by_cases h : x ≤ 100
  · obtain ⟨ha, hb⟩ := small_cert hx h
    have A : (10000 : ℝ) * rows x ≤ 31415*x + 44430*x.sqrt := by exact_mod_cast ha
    have B : (31416 : ℝ) * x ≤ 10000*rows x + 44430*x.sqrt := by exact_mod_cast hb
    have P := mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
    have T := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
    rw [rows_eq, abs_le]
    constructor <;> linarith only [A, B, P, T, Real.nat_sqrt_le_real_sqrt (a := x)]
  have hrlt : r < ((x.sqrt : ℕ) : ℝ) + 1 := by
    simpa using (Real.real_sqrt_lt_nat_sqrt_succ (a := x))
  have hs (p : ℤ × ℤ) : p ∈ box x ↔ ‖center p‖ ≤ r := by
    have hm : r ≤ ((x.sqrt + 1 : ℕ) : ℝ) := by exact_mod_cast hrlt.le
    rw [← grid_norm p (x.sqrt + 1) r hr0 hm, sqr]
    simp only [box, Finset.mem_filter, and_congr_right_iff]
    intro _
    norm_cast
  have hbox : box x ⊆ Finset.Icc (-(x.sqrt : ℤ)) x.sqrt ×ˢ Finset.Icc (-(x.sqrt : ℤ)) x.sqrt := by
    intro p hp
    have hsum : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (x : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2
    have coord (a b : ℤ) (hab : (a : ℝ)^2 + (b : ℝ)^2 ≤ x) :
        a ∈ Finset.Icc (-(x.sqrt : ℤ)) x.sqrt := by
      have hsq : (a : ℝ) ^ 2 ≤ r ^ 2 := by rw [sqr]; nlinarith [sq_nonneg (b : ℝ)]
      have habs : |(a : ℝ)| ≤ r :=
        (sq_le_sq₀ (abs_nonneg _) hr0).mp (by simpa only [sq_abs] using hsq)
      have hi : |a| < (x.sqrt : ℤ) + 1 := by exact_mod_cast habs.trans_lt hrlt
      exact Finset.mem_Icc.mpr (abs_le.mp (show |a| ≤ (x.sqrt : ℤ) by omega))
    exact Finset.mem_product.mpr ⟨coord _ _ hsum, coord p.2 p.1 (by linarith only [hsum])⟩
  have hlo := (disk_sandwich (box x) r hr hs).1
  have hhi := disk_upper_axis (box x) x.sqrt r hr0 hbox (fun p hp => (hs p).mp hp)
  have hxS : (x.sqrt : ℝ) ≤ r := Real.nat_sqrt_le_real_sqrt (a := x)
  have large : 10 ≤ r := by
    apply (sq_le_sq₀ (by norm_num) hr0).mp
    rw [sqr]
    exact_mod_cast (show 10 ^ 2 ≤ x by omega)
  have pir := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le hr0
  change |((box x).card : ℝ) - Real.pi * (x : ℝ)| ≤ (4443 / 1000 : ℝ) * r
  rw [← sqr, abs_le]
  constructor
  · nlinarith only [hlo, pir, hr0, Real.pi_pos]
  · linarith only [hhi, hxS, large]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
