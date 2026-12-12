import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Minkowski's Linear Forms Theorem in `ℝ^2`:
    if `0 < |det A| ≤ 1`, there exists nonzero `z ∈ ℤ^2` with `max_i |(A z)_i| ≤ C` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    A.det ≠ 0 → |A.det| ≤ 1 →
    ∃ z : Fin 2 → ℤ, z ≠ 0 ∧ ∀ i : Fin 2, |∑ j : Fin 2, A i j * (z j : ℝ)| ≤ C

end SharpBounds

namespace SharpBounds

open MeasureTheory Set Module
open scoped Matrix

private noncomputable def matrixIso {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  A.toLinearEquiv (Pi.basisFun ℝ ι) (isUnit_iff_ne_zero.mpr hA)

private theorem matrixIso_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) (v : ι → ℝ) :
    matrixIso A hA v = A *ᵥ v := by
  rw [matrixIso, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  rfl

private noncomputable def columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) : Basis ι ℝ (ι → ℝ) :=
  Basis.ofEquivFun (matrixIso A hA).symm

private theorem domainVolume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) :
    volume (ZSpan.fundamentalDomain (columns A hA)) = ENNReal.ofReal |A.det| := by
  have he : Matrix.of (columns A hA) = A.transpose := by
    ext i j
    change columns A hA i j = A j i
    rw [columns, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change matrixIso A hA (Pi.single i 1) j = A j i
    rw [matrixIso_apply, Matrix.mulVec_single_one]
    rfl
  rw [ZSpan.volume_fundamentalDomain, he, Matrix.det_transpose]

private theorem latticeVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0)
    (v : (Submodule.span ℤ (Set.range (columns A hA))).toAddSubgroup) (hv : v ≠ 0) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ A *ᵥ (fun j => (z j : ℝ)) = (v : ι → ℝ) := by
  classical
  have hmem : (v : ι → ℝ) ∈ Submodule.span ℤ (Set.range (columns A hA)) := v.property
  have hrepr := ((columns A hA).mem_span_iff_repr_mem ℤ _).1 hmem
  choose z hz using hrepr
  have hc : (fun j => (z j : ℝ)) = (matrixIso A hA).symm (v : ι → ℝ) := by
    funext i
    simpa only [columns, Basis.ofEquivFun_repr_apply, algebraMap_int_eq, Int.coe_castRingHom] using hz i
  have he : A *ᵥ (fun j => (z j : ℝ)) = (v : ι → ℝ) := by
    rw [← matrixIso_apply A hA, hc, LinearEquiv.apply_symm_apply]
  refine ⟨z, ?_, he⟩
  intro hz0
  apply hv
  apply Subtype.ext
  change (v : ι → ℝ) = 0
  have hzero : (fun j => (((0 : ι → ℤ) j):ℝ)) = 0 := by funext j; simp
  rw [hz0, hzero, Matrix.mulVec_zero] at he
  exact he.symm

private theorem closedBox {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) (h : |A.det| ≤ 1) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ i, |∑ j, A i j*(z j:ℝ)| ≤ 1 := by
  let b := columns A hA
  letI : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  let box : Set (ι → ℝ) := Icc (fun _ => -1) (fun _ => 1)
  have hsym : ∀ x ∈ box, -x ∈ box := by
    intro x hx
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact neg_le_neg (hx.2 i)
    · simpa only [Pi.neg_apply,neg_neg] using neg_le_neg (hx.1 i)
  have hconv : Convex ℝ box := convex_Icc _ _
  have hcompact : IsCompact box := isCompact_Icc
  have hvol : volume (ZSpan.fundamentalDomain b) * 2^finrank ℝ (ι → ℝ) ≤ volume box := by
    rw [domainVolume, Module.finrank_fintype_fun_eq_card]
    unfold box
    rw [Real.volume_Icc_pi]
    have h2 : ENNReal.ofReal ((1:ℝ)-(-1)) = 2 := by norm_num
    simp only [h2, Finset.prod_const, Finset.card_univ]
    exact mul_le_of_le_one_left' ((ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one)
  obtain ⟨v,hv,hin⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsym hconv hcompact hvol
  obtain ⟨z,hz,he⟩ := latticeVector A hA v hv
  refine ⟨z,hz,fun i => abs_le.mpr ?_⟩
  have hi : -1 ≤ (v : ι → ℝ) i ∧ (v : ι → ℝ) i ≤ 1 := ⟨hin.1 i,hin.2 i⟩
  simpa only [← he, Matrix.mulVec, dotProduct] using hi

theorem target_bound : target_pred (1) := by
  intro A hA h
  exact closedBox A hA h

end SharpBounds

#print axioms SharpBounds.target_bound
