import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Minkowski's Convex Body Theorem (Linear Forms / Box Volume in `ℝ^4`):
    for any full-rank matrix `A` and positive half-sides `t_i` with `∏ (2 t_i) > C · |det A|`,
    there exists nonzero `z ∈ ℤ^4` with `|(A z)_i| < t_i` (exact `C = 16`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (t : Fin 4 → ℝ),
    A.det ≠ 0 → (∀ i, 0 < t i) →
    C * |A.det| < ∏ i : Fin 4, (2 * t i) →
    ∃ z : Fin 4 → ℤ, z ≠ 0 ∧ ∀ i : Fin 4, |∑ j : Fin 4, A i j * (z j : ℝ)| < t i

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

private theorem openBox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ι → ℝ) (hA : A.det ≠ 0) (ht : ∀ i, 0 < t i)
    (h : 2^(Fintype.card ι) * |A.det| < ∏ i, (2*t i)) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ i, |∑ j, A i j*(z j:ℝ)| < t i := by
  let b := columns A hA
  letI : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  let box : Set (ι → ℝ) := pi univ (fun i => Ioo ((-t) i) (t i))
  have hsym : ∀ x ∈ box, -x ∈ box := by
    intro x hx i hi
    obtain ⟨hl,hu⟩ := hx i hi
    exact ⟨by simpa only [Pi.neg_apply] using neg_lt_neg hu,
      by simpa only [Pi.neg_apply,neg_neg] using neg_lt_neg hl⟩
  have hconv : Convex ℝ box := convex_pi fun _ _ => convex_Ioo _ _
  have hvol : volume (ZSpan.fundamentalDomain b) * 2^finrank ℝ (ι → ℝ) < volume box := by
    rw [domainVolume, Module.finrank_fintype_fun_eq_card, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2), ← ENNReal.ofReal_mul (abs_nonneg A.det)]
    unfold box
    rw [Real.volume_pi_Ioo, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      change 0 ≤ t i - (- t i)
      linarith only [ht i])]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    simpa only [Pi.neg_apply, sub_neg_eq_add, ← two_mul, mul_comm |A.det|] using h
  obtain ⟨v,hv,hin⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsym hconv hvol
  obtain ⟨z,hz,he⟩ := latticeVector A hA v hv
  refine ⟨z,hz,fun i => abs_lt.mpr ?_⟩
  have hi := hin i (Set.mem_univ i)
  change -t i < (v : ι → ℝ) i ∧ (v : ι → ℝ) i < t i at hi
  simpa only [← he, Matrix.mulVec, dotProduct] using hi

theorem target_bound : target_pred (16) := by
  intro A t hA ht h
  apply openBox A t hA ht
  simpa only [Fintype.card_fin, show (2:ℝ)^4 = 16 by norm_num] using h

end SharpBounds

#print axioms SharpBounds.target_bound
