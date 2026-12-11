/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22GaussCircleJacobiR2AvgBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22GaussCircleJacobiR2AvgBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b22-gauss-circle-jacobi-r2-avg/ (exclude .lake/) -/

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

/-- Airtight Mathlib-bound spec: for all `x ≥ 1`, the sum of `r₂(n)` (lattice points on
    `a² + b² = n`) satisfies `|∑_{n ≤ x} r₂(n) - π x| ≤ C * √x`. -/
def B22GaussCircleJacobiR2AvgBound (C : ℝ) : Prop :=
  ∀ x : ℕ, 1 ≤ x →
    let R := Nat.sqrt x + 1
    let N := ((Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (x : ℤ))).card
    |(N : ℝ) - Real.pi * (x : ℝ)| ≤ C * Real.sqrt (x : ℝ)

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
  10000 * rows x ≤ 31415*x + 46000*x.sqrt ∧ 31416*x ≤ 10000*rows x + 46000*x.sqrt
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

theorem target_bound : B22GaussCircleJacobiR2AvgBound (46/10) := by
  intro x hx
  change |((box x).card:ℝ) - Real.pi * x| ≤ _
  let r := Real.sqrt (x:ℝ)
  have sqr : r^2 = x := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr : 1 ≤ r := (Real.one_le_sqrt).mpr (by exact_mod_cast hx)
  by_cases h : x ≤ 100
  · obtain ⟨ha,hb⟩ := small_cert hx h
    have A : (10000:ℝ)*rows x ≤ 31415*x+46000*x.sqrt := by exact_mod_cast ha
    have B : (31416:ℝ)*x ≤ 10000*rows x+46000*x.sqrt := by exact_mod_cast hb
    have P := mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (Nat.cast_nonneg x : (0:ℝ) ≤ x)
    have T := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (Nat.cast_nonneg x : (0:ℝ) ≤ x)
    rw [rows_eq,abs_le]
    constructor <;> linarith only [A,B,P,T,Real.nat_sqrt_le_real_sqrt (a := x)]
  have hs (p : ℤ × ℤ) : p ∈ box x ↔ ‖center p‖ ≤ r := by
    have hm : r ≤ ((x.sqrt+1 : ℕ):ℝ) := by simpa using (Real.real_sqrt_lt_nat_sqrt_succ (a := x)).le
    rw [← grid_norm p (x.sqrt+1) r (by linarith) hm, sqr]
    simp only [box, Finset.mem_filter, and_congr_right_iff]
    intro _
    norm_cast
  have ⟨lo,hi⟩ := disk_sandwich (box x) r hr hs
  have large : 10 ≤ r := by
    apply (sq_le_sq₀ (by norm_num) (by linarith)).mp
    rw [sqr]; exact_mod_cast (show 10^2 ≤ x by omega)
  have pib := Real.pi_lt_d6.le
  have pir := mul_le_mul_of_nonneg_right pib (by linarith : 0 ≤ r)
  change |((box x).card:ℝ) - Real.pi * x| ≤ (46/10:ℝ)*r
  rw [← sqr,abs_le]
  constructor <;> nlinarith only [lo,hi,large,pib,pir,Real.pi_pos]

end SharpBounds
set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
