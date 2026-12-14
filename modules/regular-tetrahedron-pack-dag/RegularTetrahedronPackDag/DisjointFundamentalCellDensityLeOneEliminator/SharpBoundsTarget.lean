import RegularTetrahedronPackDag.Specs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp

open Set MeasureTheory
open scoped ENNReal

namespace RegularTetrahedronPackDag.SimplexVolume

abbrev V := Fin 3 → ℝ

def std : Set V := {x | (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ 1}

private def ordered : Set V := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1}

private def simplexToOrdered : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; 1,1,0; 1,1,1]

private theorem toOrdered_image : (Matrix.toLin' simplexToOrdered) '' std = ordered := by
  have linear_coordinates (x : V) :
      (Matrix.toLin' simplexToOrdered x) = ![x 0, x 0 + x 1, x 0 + x 1 + x 2] := by
    ext i
    fin_cases i <;> simp [simplexToOrdered, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h₀ := hv.1 (0 : Fin 3)
    have h₁ := hv.1 (1 : Fin 3)
    have h₂ := hv.1 (2 : Fin 3)
    have hsum := hv.2
    rw [Fin.sum_univ_three] at hsum
    rw [linear_coordinates]
    change 0 ≤ v 0 ∧ v 0 ≤ v 0 + v 1 ∧ v 0 + v 1 ≤ v 0 + v 1 + v 2 ∧
      v 0 + v 1 + v 2 ≤ 1
    exact ⟨h₀,by linarith,by linarith,hsum⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    let y : V := ![x 0, x 1 - x 0, x 2 - x 1]
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · intro j
      fin_cases j
      · exact h₀
      · exact sub_nonneg.mpr h₁
      · exact sub_nonneg.mpr h₂
    · rw [Fin.sum_univ_three]
      change x 0 + (x 1 - x 0) + (x 2 - x 1) ≤ 1
      linarith
    · rw [linear_coordinates]
      ext j
      fin_cases j <;> simp [y]

private theorem volume_ordered : volume ordered = volume std := by
  rw [← toOrdered_image, Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  have hd : simplexToOrdered.det = 1 := by
    rw [Matrix.det_fin_three]
    norm_num [simplexToOrdered]
  simp [hd]

private def chamber (σ : Equiv.Perm (Fin 3)) : Set V := {x | (fun i => x (σ i)) ∈ ordered}

private theorem measurable_ordered : MeasurableSet ordered := by
  exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
      ((measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 2)).inter
        (measurableSet_le (measurable_pi_apply 2) measurable_const)))

private theorem vol_chamber (σ : Equiv.Perm (Fin 3)) : volume (chamber σ) = volume ordered := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm
  have hpre : chamber σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm) ⁻¹' ordered := by
    ext x
    have hx : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm) x = (fun i => x (σ i)) := by
      funext i
      simpa only [Equiv.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ) x (σ i)
    change (fun i => x (σ i)) ∈ ordered ↔ _
    rw [Set.mem_preimage, hx]
  rw [hpre]
  exact h.measure_preimage measurable_ordered.nullMeasurableSet

private theorem cube_subset_chambers :
    Set.pi Set.univ (fun _ : Fin 3 => Icc (0 : ℝ) 1) ⊆ ⋃ σ : Equiv.Perm (Fin 3), chamber σ := by
  intro x hx
  have h₀ := hx (0 : Fin 3) (Set.mem_univ _)
  have h₁ := hx (1 : Fin 3) (Set.mem_univ _)
  have h₂ := hx (2 : Fin 3) (Set.mem_univ _)
  apply Set.mem_iUnion.mpr
  by_cases h01 : x 0 ≤ x 1
  · by_cases h12 : x 1 ≤ x 2
    · exact ⟨Equiv.refl _, h₀.1,h01,h12,h₂.2⟩
    · by_cases h02 : x 0 ≤ x 2
      · refine ⟨Equiv.swap 1 2, ?_⟩
        simpa [chamber,ordered,Equiv.swap_apply_def] using
          And.intro h₀.1 (And.intro h02 (And.intro (le_of_not_ge h12) h₁.2))
      · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), ?_⟩
        simpa [chamber,ordered,Equiv.swap_apply_def] using
          And.intro h₂.1 (And.intro (le_of_not_ge h02) (And.intro h01 h₁.2))
  · by_cases h02 : x 0 ≤ x 2
    · refine ⟨Equiv.swap 0 1, ?_⟩
      simpa [chamber,ordered,Equiv.swap_apply_def] using
        And.intro h₁.1 (And.intro (le_of_not_ge h01) (And.intro h02 h₂.2))
    · by_cases h12 : x 1 ≤ x 2
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), ?_⟩
        simpa [chamber,ordered,Equiv.swap_apply_def] using
          And.intro h₁.1 (And.intro h12 (And.intro (le_of_not_ge h02) h₀.2))
      · refine ⟨Equiv.swap 0 2, ?_⟩
        simpa [chamber,ordered,Equiv.swap_apply_def] using
          And.intro h₂.1 (And.intro (le_of_not_ge h12) (And.intro (le_of_not_ge h01) h₀.2))

theorem std_volume_lower : (1/6 : ℝ≥0∞) ≤ volume std := by
  have hvol : volume (Set.pi Set.univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)) = 1 := by
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hh := (measure_mono cube_subset_chambers : volume _ ≤ volume _).trans
    (measure_iUnion_le chamber)
  rw [hvol] at hh
  simp only [vol_chamber, volume_ordered, tsum_fintype, Finset.sum_const,
    nsmul_eq_mul] at hh
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_fin]
    decide
  change 1 ≤ (Fintype.card (Equiv.Perm (Fin 3)) : ℝ≥0∞) * volume std at hh
  rw [hc] at hh
  norm_num at hh
  exact (ENNReal.div_le_iff (by norm_num : (6:ℝ≥0∞) ≠ 0) (by simp)).2 (by simpa [mul_comm] using hh)

end RegularTetrahedronPackDag.SimplexVolume

open Set MeasureTheory
open scoped ENNReal

namespace RegularTetrahedronPackDag.LatticeCellVolume

abbrev V := Fin 3 → ℝ
abbrev Z := Fin 3 → ℤ

def intPoint (z : Z) : V := fun j => (z j : ℝ)

noncomputable def shift (L : Matrix (Fin 3) (Fin 3) ℝ) (z : Z) : V :=
  Matrix.toLin' L (intPoint z)

theorem shift_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (z : Z) (j : Fin 3) :
    shift L z j = ∑ k, L j k * (z k : ℝ) := rfl

private theorem intPoint_add (a b : Z) : intPoint (a+b) = intPoint a + intPoint b := by
  ext i
  simp [intPoint]

private theorem intPoint_zero : intPoint 0 = 0 := by ext i; simp [intPoint]

@[instance_reducible] private noncomputable def latticeAction (L : Matrix (Fin 3) (Fin 3) ℝ) : AddAction Z V where
  vadd z x := shift L z + x
  zero_vadd x := by
    change shift L 0 + x = x
    simp [shift,intPoint_zero]
  add_vadd a b x := by
    change shift L (a + b) + x = shift L a + (shift L b + x)
    rw [shift, intPoint_add, map_add, add_assoc]
    rfl

theorem volume_le_det_of_disjoint_translates (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : L.det ≠ 0)
    (U : Set V) (hU : MeasurableSet U)
    (hdis : ∀ z : Z, z ≠ 0 → Disjoint U ((fun p => shift L z + p) '' U)) :
    volume U ≤ ENNReal.ofReal |L.det| := by
  letI : AddAction Z V := latticeAction L
  have hact (z : Z) (p : V) : z +ᵥ p = shift L z + p := rfl
  letI : MeasurableConstVAdd Z V := ⟨fun z => (measurable_id.const_add (shift L z))⟩
  letI : VAddInvariantMeasure Z V (volume : Measure V) :=
    ⟨fun z _ hs => (measurePreserving_add_left volume (shift L z)).measure_preimage hs.nullMeasurableSet⟩
  let f := Matrix.toLin' L
  have hf : IsUnit f.det := by
    change IsUnit (LinearMap.det (Matrix.toLin' L))
    rw [LinearMap.det_toLin']
    exact hL.isUnit
  let e := LinearMap.equivOfIsUnitDet hf
  have he (p : V) : e p = f p := LinearMap.equivOfIsUnitDet_apply _ _
  let C : Set V := Set.pi Set.univ (fun _ => Ico (0:ℝ) 1)
  let F := e.symm ⁻¹' C
  have hC : MeasurableSet C := MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)
  have hF : MeasurableSet F := hC.preimage e.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hround (z : Z) (p : V) : e.symm (z +ᵥ p) = intPoint z + e.symm p := by
    rw [hact, map_add]
    change e.symm (f (intPoint z)) + e.symm p = _
    rw [← he, e.symm_apply_apply]
  have hd : IsAddFundamentalDomain Z F (volume : Measure V) := by
    apply IsAddFundamentalDomain.mk' hF.nullMeasurableSet
    intro p
    let a := e.symm p
    let z : Z := fun j => -⌊a j⌋
    refine ⟨z, ?_, ?_⟩
    · change e.symm (z +ᵥ p) ∈ C
      rw [hround]
      exact fun j _ => by
        change ((-⌊a j⌋ : ℤ) : ℝ) + a j ∈ Ico 0 1
        have hlo := Int.floor_le (a j)
        have hhi := Int.lt_floor_add_one (a j)
        push_cast
        exact ⟨by linarith, by linarith⟩
    · intro y hy
      change e.symm (y +ᵥ p) ∈ C at hy
      rw [hround] at hy
      ext j
      have H : (y j : ℝ) + a j ∈ Ico (0:ℝ) 1 := hy j (Set.mem_univ _)
      have H' := Int.floor_eq_zero_iff.mpr H
      rw [Int.floor_intCast_add] at H'
      change y j = -⌊a j⌋
      omega
  have hvol : volume F = ENNReal.ofReal |L.det| := by
    have hFC : F = f '' C := by
      ext p
      constructor
      · intro hp
        exact ⟨e.symm p, hp, (he _).symm.trans (e.apply_symm_apply _)⟩
      · rintro ⟨q,hq,rfl⟩
        change e.symm (f q) ∈ C
        rwa [← he, e.symm_apply_apply]
    rw [hFC, Measure.addHaar_image_linearMap]
    change ENNReal.ofReal |(Matrix.toLin' L).det| * volume C = _
    rw [LinearMap.det_toLin']
    have hvolC : volume C = 1 := by
      unfold C
      rw [volume_pi_pi]
      simp [Real.volume_Ico]
    rw [hvolC, mul_one]
  rw [← hvol]
  by_contra! h
  obtain ⟨a,ha,b,hb,z,hz,hza⟩ := hd.exists_ne_zero_vadd_eq hU.nullMeasurableSet h
  exact Set.disjoint_left.mp (hdis z hz) hb ⟨a,ha,hza⟩

end RegularTetrahedronPackDag.LatticeCellVolume

open RegularTetrahedronPackDag.Specs

noncomputable def tetEdgeMatrix (rot : Matrix (Fin 3) (Fin 3) ℝ) (tr : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => RegularTetVertices rot tr j.succ i - RegularTetVertices rot tr 0 i

def standardTetEdgeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -2, -2; -2, 0, -2; -2, -2, 0]

theorem tetEdgeMatrix_eq_mul (rot : Matrix (Fin 3) (Fin 3) ℝ) (tr : Fin 3 → ℝ) :
    tetEdgeMatrix rot tr = rot * standardTetEdgeMatrix := by
  ext i j
  fin_cases j <;>
    simp [tetEdgeMatrix, standardTetEdgeMatrix, RegularTetVertices, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

theorem tetEdgeMatrix_det (rot : Matrix (Fin 3) (Fin 3) ℝ) (tr : Fin 3 → ℝ)
    (hrot : rot.det = 1) : |(tetEdgeMatrix rot tr).det| = 16 := by
  have hd : standardTetEdgeMatrix.det = -16 := by
    rw [Matrix.det_fin_three]
    norm_num [standardTetEdgeMatrix]
  rw [tetEdgeMatrix_eq_mul, Matrix.det_mul, hrot, hd]
  norm_num

open MeasureTheory

theorem tetEdgeMatrix_volume (rot : Matrix (Fin 3) (Fin 3) ℝ) (tr : Fin 3 → ℝ)
    (hrot : rot.det = 1) (s : Set (Fin 3 → ℝ)) :
    volume ((Matrix.toLin' (tetEdgeMatrix rot tr)) '' s) =
      ENNReal.ofReal 16 * volume s := by
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', tetEdgeMatrix_det rot tr hrot]

open Set MeasureTheory
open scoped ENNReal

namespace RegularTetrahedronPackDag.DisjointFundamentalCellDensityLeOneEliminator

open Specs SimplexVolume
open LatticeCellVolume (shift shift_apply)

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private theorem std_compact : IsCompact std := by
  have hcont : Continuous (fun x : V => ∑ j : Fin 3, x j) := by
    simp only [Fin.sum_univ_three]
    exact ((continuous_apply (0 : Fin 3)).add (continuous_apply 1)).add (continuous_apply 2)
  have hrepr : std = ((⋂ j : Fin 3, {x : V | 0 ≤ x j}) ∩ {x : V | (∑ j, x j) ≤ 1}) := by
    ext x
    simp [std]
  have hc : IsClosed std := by
    rw [hrepr]
    exact (isClosed_iInter fun j : Fin 3 =>
      isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_le hcont continuous_const)
  refine (isCompact_Icc (a := (0:V)) (b := 1)).of_isClosed_subset hc ?_
  intro x hx
  refine ⟨hx.1, fun j => le_trans ?_ hx.2⟩
  exact Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ j)

private noncomputable def offset (R : Mat) (t : V) (q : ℝ) : V :=
  RegularTetVertices R t 0 + Matrix.toLin' (tetEdgeMatrix R t) (fun _ => (1-q)/4)

private noncomputable def contracted (R : Mat) (t : V) (q : ℝ) : Set V :=
  (fun x => offset R t q + Matrix.toLin' (q • tetEdgeMatrix R t) x) '' std

private theorem contracted_compact (R : Mat) (t : V) (q : ℝ) :
    IsCompact (contracted R t q) :=
  std_compact.image (continuous_const.add (Matrix.toLin' (q • tetEdgeMatrix R t)).continuous_of_finiteDimensional)

private noncomputable def weights (q : ℝ) (x : V) : Fin 4 → ℝ :=
  Fin.cases (1 - ∑ j, (q * x j + (1-q)/4)) (fun j => q * x j + (1-q)/4)

private theorem sum_weights (q : ℝ) (x : V) : ∑ i, weights q x i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [weights]

private theorem weights_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {x : V} (hx : x ∈ std) :
    ∀ i, 0 < weights q x i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0 < 1 - ∑ j : Fin 3, (q * x j + (1-q)/4)
    have hh := mul_le_mul_of_nonneg_left hx.2 hq.le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num at hh ⊢
    linarith
  · change 0 < q * x j + (1-q)/4
    have := mul_nonneg hq.le (hx.1 j)
    linarith

private theorem weighted_vertex (R : Mat) (t : V) (q : ℝ) (x : V) (j : Fin 3) :
    (offset R t q + Matrix.toLin' (q • tetEdgeMatrix R t) x) j =
      ∑ i, weights q x i * RegularTetVertices R t i j := by
  rw [Fin.sum_univ_succ]
  simp only [Pi.add_apply, offset, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul, tetEdgeMatrix, weights, Fin.cases_zero, Fin.cases_succ,
    Fin.sum_univ_three]
  ring

private theorem volume_contracted (R : Mat) (t : V) (hR : R.det = 1) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (q^3 * (8/3)) ≤ volume (contracted R t q) := by
  let E := q • tetEdgeMatrix R t
  have hi : contracted R t q = (fun p => -offset R t q + p) ⁻¹' (Matrix.toLin' E '' std) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,by simp [E]⟩
    · rintro ⟨x,hx,hxp⟩
      refine ⟨x,hx,?_⟩
      change offset R t q + Matrix.toLin' E x = p
      rw [hxp]
      simp
  rw [hi, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  have hd : |E.det| = q^3 * 16 := by
    dsimp [E]
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (pow_nonneg hq.le _), tetEdgeMatrix_det R t hR]
  rw [hd]
  have hconst : ENNReal.ofReal (8 / 3) ≤ ENNReal.ofReal 16 * (1/6) := by
    have hunit : (1/6 : ℝ≥0∞) = ENNReal.ofReal ((1:ℝ)/6) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 6)]
      norm_num
    rw [hunit]
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
    norm_num
  rw [ENNReal.ofReal_mul (pow_nonneg hq.le 3), ENNReal.ofReal_mul (pow_nonneg hq.le 3), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hconst.trans (mul_le_mul_of_nonneg_left std_volume_lower zero_le)) zero_le

private def dot (n p : V) : ℝ := ∑ j, n j * p j

private theorem some_vertex_lt (R : Mat) (t : V) (hR : R.det = 1) (n : V) (b : ℝ)
    (hn : ∃ j, n j ≠ 0) (h : ∀ i, dot n (RegularTetVertices R t i) ≤ b) :
    ∃ i, dot n (RegularTetVertices R t i) < b := by
  by_contra! hge
  have heq (i : Fin 4) : dot n (RegularTetVertices R t i) = b := le_antisymm (h i) (hge i)
  let E := (tetEdgeMatrix R t).transpose
  let f := Matrix.toLin' E
  have hf : IsUnit f.det := by
    rw [LinearMap.det_toLin', Matrix.det_transpose]
    exact (abs_pos.mp (by rw [tetEdgeMatrix_det R t hR]; norm_num)).isUnit
  have hfn : f n = 0 := by
    ext i
    change (∑ j, (RegularTetVertices R t i.succ j - RegularTetVertices R t 0 j) * n j) = 0
    simp only [sub_mul, Finset.sum_sub_distrib]
    simpa [dot, mul_comm] using sub_eq_zero.mpr ((heq i.succ).trans (heq 0).symm)
  let e := LinearMap.equivOfIsUnitDet hf
  have hn0 : n = 0 := e.injective (by
    rw [LinearMap.equivOfIsUnitDet_apply, map_zero]
    exact hfn)
  obtain ⟨j,hj⟩ := hn
  exact hj (congrFun hn0 j)

private theorem dot_contracted (R : Mat) (t : V) (q : ℝ) (x n : V) :
    dot n (offset R t q + Matrix.toLin' (q • tetEdgeMatrix R t) x) =
      ∑ i, weights q x i * dot n (RegularTetVertices R t i) := by
  unfold dot
  simp only [weighted_vertex, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem translated_vertex (R : Mat) (t v : V) (i : Fin 4) (j : Fin 3) :
    RegularTetVertices R (t+v) i j = RegularTetVertices R t i j + v j := by
  fin_cases i <;> simp [RegularTetVertices, add_assoc]

private theorem dot_translated_contracted (R : Mat) (t : V) (q : ℝ) (x n v : V) :
    dot n (v + (offset R t q + Matrix.toLin' (q • tetEdgeMatrix R t) x)) =
      ∑ i, weights q x i * dot n (RegularTetVertices R (t+v) i) := by
  have h j : (v + (offset R t q + Matrix.toLin' (q • tetEdgeMatrix R t) x)) j =
      ∑ i, weights q x i * RegularTetVertices R (t+v) i j := by
    rw [Pi.add_apply, weighted_vertex]
    simp only [translated_vertex, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights, one_mul]
    exact add_comm _ _
  unfold dot
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem separated_contracted {R S : Mat} {t u v : V} (hR : R.det = 1)
    (h : SeparatingPlane3D (RegularTetVertices R t) (RegularTetVertices S (u+v)))
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Disjoint (contracted R t q) ((fun p => v + p) '' contracted S u q) := by
  obtain ⟨n,b,hn,hleft,hright⟩ := h
  rw [Set.disjoint_left]
  rintro p ⟨x,hx,hxp⟩ ⟨_,⟨y,hy,rfl⟩,hyp⟩
  have hp₁ : dot n p < b := by
    rw [← hxp, dot_contracted]
    conv_rhs => rw [← one_mul b, ← sum_weights q x, Finset.sum_mul]
    apply Finset.sum_lt_sum
    · exact fun i _ => mul_le_mul_of_nonneg_left (hleft i) (weights_pos hq hq1 hx i).le
    · obtain ⟨i,hi⟩ := some_vertex_lt R t hR n b hn hleft
      exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (weights_pos hq hq1 hx i)⟩
  have hp₂ : b ≤ dot n p := by
    rw [← hyp, dot_translated_contracted]
    conv_lhs => rw [← one_mul b, ← sum_weights q y, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hright i) (weights_pos hq hq1 hy i).le
  exact (not_lt_of_ge hp₂) hp₁

private theorem unscale {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ q : ℝ, 0 < q → q < 1 → a * q^3 ≤ b) : a ≤ b := by
  by_contra! hba
  let q := 1 - (a-b)/(6*a)
  have hprod : a * (1-q) = (a-b)/6 := by
    dsimp [q]
    field_simp
    ring
  have hq1 : q < 1 := by
    dsimp [q]
    have := div_pos (sub_pos.mpr hba) (mul_pos (by norm_num : (0:ℝ) < 6) ha)
    linarith
  have hq : 0 < q := by
    by_contra! hn
    have := mul_nonneg ha.le (neg_nonneg.mpr hn)
    nlinarith
  have hq3 : 1 - 3*(1-q) ≤ q^3 := by
    have hh := mul_nonneg (sq_nonneg (q-1)) (by linarith : 0 ≤ q+2)
    nlinarith
  have hr := (mul_le_mul_of_nonneg_left hq3 ha.le).trans (h q hq hq1)
  nlinarith

theorem tet_packing_density_le1_ok : DisjointFundamentalCellDensityLeOneEliminatorSpec := by
  intro m L rot tr hm hL hrot hsep
  have hL0 : L.det ≠ 0 := abs_pos.mp hL
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_iff₀ hL).2
  rw [one_mul]
  apply unscale (by positivity) hL
  intro q hq hq1
  let S : Fin m → Set V := fun r => contracted (rot r) (tr r) q
  let U : Set V := ⋃ r, S r
  have hs r : MeasurableSet (S r) := (contracted_compact (rot r) (tr r) q).measurableSet
  have hdis (r s : Fin m) (z : Fin 3 → ℤ) (h : r ≠ s ∨ z ≠ 0) :
      Disjoint (S r) ((fun p => shift L z + p) '' S s) := by
    apply separated_contracted (hrot r).2 ?_ hq hq1
    exact hsep r s z h
  have hp : Pairwise (fun r s => Disjoint (S r) (S s)) := by
    intro r s hrs
    have hh := hdis r s 0 (Or.inl hrs)
    have hz : shift L 0 = 0 := by
      ext j
      simp [shift_apply]
    simpa [hz] using hh
  have ht (z : Fin 3 → ℤ) (hz : z ≠ 0) :
      Disjoint U ((fun p => shift L z + p) '' U) := by
    rw [Set.disjoint_left]
    rintro p hp ⟨x,hx,rfl⟩
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hp
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hdis r s z (Or.inr hz)) hr ⟨x,hs,rfl⟩
  have hu := LatticeCellVolume.volume_le_det_of_disjoint_translates L hL0 U (MeasurableSet.iUnion hs) ht
  have hv : ENNReal.ofReal ((m:ℝ) * (8/3) * q^3) ≤ volume U := by
    rw [show U = ⋃ r, S r by rfl, measure_iUnion hp hs, tsum_fintype]
    calc
      _ = ∑ _ : Fin m, ENNReal.ofReal (q^3 * (8/3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
      _ ≤ _ := Finset.sum_le_sum fun r _ => volume_contracted _ _ (hrot r).2 hq
  exact (ENNReal.ofReal_le_ofReal_iff hL.le).1 (hv.trans hu)

end RegularTetrahedronPackDag.DisjointFundamentalCellDensityLeOneEliminator
