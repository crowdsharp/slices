import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Minkowski Convex Body Factor Frontier: 2D c₁ vs. 3D c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ A : Matrix (Fin 2) (Fin 2) ℝ, |A.det| = 1 → c1 ≤ 4 → ∃ z : Fin 2 → ℤ, z ≠ 0 ∧ ∀ i, |∑ j, A i j * (z j : ℝ)| ≤ 1) ∧ (∀ B : Matrix (Fin 3) (Fin 3) ℝ, |B.det| = 1 → c2 ≤ 8 → ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ ∀ i, |∑ j, B i j * (z j : ℝ)| ≤ 1) ∧ c1 ≤ 4 ∧ c2 ≤ 8

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

open MeasureTheory Matrix

private theorem unitDetCube {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : |A.det| = 1) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧ ∀ i, |∑ j, A i j * (z j : ℝ)| ≤ 1 := by
  have hA0 : A.det ≠ 0 := by
    intro hz
    simp [hz] at hA
  let B : Set (Fin d → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  let S := A.toLin' ⁻¹' B
  letI : Invertible A.det := invertibleOfNonzero hA0
  let e := A.toLinearEquiv' (Matrix.invertibleOfDetInvertible A)
  have he : (e : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = A.toLin' :=
    Matrix.toLinearEquiv'_apply _ _
  have hcpt : IsCompact S := by
    have hb : IsCompact B := isCompact_Icc
    have h := e.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr hb
    change IsCompact ((e : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ⁻¹' B) at h
    rwa [he] at h
  have hconv : Convex ℝ S := (convex_Icc _ _).linear_preimage A.toLin'
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    change A.toLin' y ∈ B at hy
    change A.toLin' (-y) ∈ B
    rw [map_neg]
    exact ⟨fun i => by have h := hy.2 i; change -1 ≤ -(A.toLin' y i); linarith,
      fun i => by have h := hy.1 i; change -(A.toLin' y i) ≤ 1; linarith⟩
  have hvolB : volume B = (2 : ENNReal) ^ d := by
    rw [show B = Set.Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1) from rfl,
      Real.volume_Icc_pi]
    simp [show ((1 : ℝ) - -1) = 2 by norm_num]
  have hdet : LinearMap.det A.toLin' ≠ 0 := by
    simpa only [LinearMap.det_toLin'] using hA0
  have hvolS : volume S = (2 : ENNReal)^d := by
    change volume (A.toLin' ⁻¹' B) = _
    rw [MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet, LinearMap.det_toLin',
      abs_inv, hA, inv_one, ENNReal.ofReal_one, one_mul, hvolB]
  let b := Pi.basisFun ℝ (Fin d)
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hmemL (m : Fin d → ℤ) : (fun i => (m i : ℝ)) ∈ L :=
    (b.mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp [b]⟩)
  have hcoordL (x : L) (i : Fin d) : ∃ m : ℤ, (m : ℝ) = (x : Fin d → ℝ) i := by
    obtain ⟨m, hm⟩ := (b.mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [b, Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin d → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext hm)⟩
  have hfund : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hb : Matrix.of b = 1 := by
      ext i j
      simp [b, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hb, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain b) *
      2 ^ Module.finrank ℝ (Fin d → ℝ) ≤ volume S := by
    rw [hfund, Module.finrank_fin_fun, one_mul, hvolS]
  obtain ⟨x, hx0, hx⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) (L := L) hsymm hconv hcpt hvol
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    rw [← hm i, h0]
    simp
  · intro i
    have hxm : (x : Fin d → ℝ) = fun j => (m j : ℝ) := funext fun j => (hm j).symm
    change A.toLin' (x : Fin d → ℝ) ∈ B at hx
    have hlo := hx.1 i
    have hhi := hx.2 i
    rw [hxm] at hlo hhi
    exact abs_le.mpr ⟨hlo, hhi⟩

theorem target_point : pareto_pred (4) (8) := by
  exact ⟨fun A hA _ => unitDetCube A hA, fun B hB _ => unitDetCube B hB, le_rfl, le_rfl⟩

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
