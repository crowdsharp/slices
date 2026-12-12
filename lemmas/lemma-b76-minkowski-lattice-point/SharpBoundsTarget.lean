/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b76_minkowski_lattice_point_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b76_minkowski_lattice_point_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b76-minkowski-lattice-point`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b76-minkowski-lattice-point/ (exclude .lake/) -/

import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.NormNum

open MeasureTheory Set
open scoped ENNReal

/- @donor: unimodular-lattice-point-in-box | Compact Minkowski applied to the preimage of the unit box under any unimodular real matrix -/
section CrowdSharpDonor

theorem unimodular_box_lattice_point {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : |A.det| = 1) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ i, |∑ j, A i j * (z j : ℝ)| ≤ 1 := by
  classical
  let b := Pi.basisFun ℝ ι
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let T := A.toLin'
  let box : Set (ι → ℝ) := Icc (-1 : ι → ℝ) 1
  let S := T ⁻¹' box
  have hdet : LinearMap.det T = A.det := LinearMap.det_toLin' A
  have hdet0 : LinearMap.det T ≠ 0 := by
    rw [hdet]
    intro hz
    simp [hz] at hA
  let e := T.equivOfDetNeZero hdet0
  have hs : S = e.symm '' box := by
    change e ⁻¹' box = e.symm '' box
    exact (Equiv.image_symm_eq_preimage e.toEquiv box).symm
  have hcompact : IsCompact S := by
    rw [hs]
    exact isCompact_Icc.image e.symm.toLinearMap.continuous_of_finiteDimensional
  have hconv : Convex ℝ S := (convex_Icc _ _).linear_preimage T
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    change T x ∈ box at hx
    change T (-x) ∈ box
    rw [map_neg]
    exact ⟨fun i => by simpa using neg_le_neg (hx.2 i),
      fun i => by simpa using neg_le_neg (hx.1 i)⟩
  have hfund : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hb : Matrix.of b = (1 : Matrix ι ι ℝ) := by
      ext i j
      simp [b,Matrix.one_apply,Pi.basisFun_apply,Pi.single_apply,eq_comm]
    rw [hb,Matrix.det_one,abs_one,ENNReal.ofReal_one]
  have hvol : volume S = (2 : ℝ≥0∞) ^ Fintype.card ι := by
    change volume (T ⁻¹' box) = _
    rw [MeasureTheory.Measure.addHaar_preimage_linearMap volume hdet0, hdet, abs_inv,hA]
    simp only [inv_one,ENNReal.ofReal_one,one_mul,box,Real.volume_Icc_pi]
    simp only [Pi.neg_apply, Pi.one_apply, sub_neg_eq_add]
    norm_num
  haveI : Countable L := Function.Injective.countable
    (f := fun x : L => fun i => Int.floor (b.repr (x : ι → ℝ) i)) (by
      intro x y he
      apply Subtype.ext
      apply b.repr.injective
      ext i
      obtain ⟨m, hm⟩ := (b.mem_span_iff_repr_mem ℤ (x : ι → ℝ)).mp x.property i
      obtain ⟨n, hn⟩ := (b.mem_span_iff_repr_mem ℤ (y : ι → ℝ)).mp y.property i
      have hi := congrFun he i
      change ⌊b.repr (x : ι → ℝ) i⌋ = ⌊b.repr (y : ι → ℝ) i⌋ at hi
      rw [← hm, ← hn] at hi
      change ⌊(m : ℝ)⌋ = ⌊(n : ℝ)⌋ at hi
      simp only [Int.floor_intCast] at hi
      rw [← hm, ← hn, hi])
  have hbound : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (ι → ℝ) ≤ volume S := by
    rw [hfund,hvol,one_mul,Module.finrank_fintype_fun_eq_card]
  obtain ⟨x,hx0,hxS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := L) (ZSpan.isAddFundamentalDomain' b volume) hsymm hconv hcompact hbound
  choose z hz using (b.mem_span_iff_repr_mem ℤ (x : ι → ℝ)).mp x.property
  have hx : (fun i => (z i : ℝ)) = (x : ι → ℝ) := funext fun i => by simpa [b] using hz i
  refine ⟨z,?_,?_⟩
  · intro hz0
    apply hx0
    apply Subtype.ext
    rw [← hx,hz0]
    funext i
    simp
  · intro i
    have hbox : T (x : ι → ℝ) ∈ box := hxS
    have hi : |T (x : ι → ℝ) i| ≤ 1 := abs_le.mpr ⟨hbox.1 i,hbox.2 i⟩
    rw [← hx] at hi
    simpa [T,Matrix.toLin'_apply,Matrix.mulVec,dotProduct] using hi

example (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : |A.det| = 1) :
    ∃ z : Fin 2 → ℤ, z ≠ 0 ∧ ∀ i, |∑ j, A i j * (z j : ℝ)| ≤ 1 :=
  unimodular_box_lattice_point A hA

end CrowdSharpDonor
/- @end_donor -/

namespace CrowdSharp.Lemmas

/-- Minkowski's Fundamental Lattice Point Theorem: Geometry-of-numbers engine for class numbers and sphere packings. -/
noncomputable def lemma_b76_minkowski_lattice_point_spec : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ), |A.det| = 1 → ∃ z : Fin 2 → ℤ, z ≠ 0 ∧ ∀ i : Fin 2, |∑ j : Fin 2, A i j * (z j : ℝ)| ≤ 1

theorem target_lemma : lemma_b76_minkowski_lattice_point_spec := by
  intro A hA
  exact unimodular_box_lattice_point A hA

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
