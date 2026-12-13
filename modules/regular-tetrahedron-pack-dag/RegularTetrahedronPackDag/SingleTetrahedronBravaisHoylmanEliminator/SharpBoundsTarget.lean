import RegularTetrahedronPackDag.Specs
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RegularTetrahedronPackDag.SingleTetrahedronBravaisHoylmanEliminator

open Specs MeasureTheory
open scoped Matrix ENNReal

private theorem smallCubeLatticeVector (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hne : D.det ≠ 0) (hsmall : |D.det| < 1) :
    ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ ∀ i, |(D *ᵥ (fun j => (z j : ℝ))) i| < 1 := by
  let e := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) D (isUnit_iff_ne_zero.mpr hne)
  let b := (Pi.basisFun ℝ (Fin 3)).map e
  have e_apply (x : Fin 3 → ℝ) : e x = D *ᵥ x := by
    simp [e, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin']
  have b_apply (i j : Fin 3) : b i j = D j i := by
    simp [b, e_apply, Pi.basisFun_apply]
  let C := Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-1 : ℝ) 1)
  have cube_symm (x : Fin 3 → ℝ) (hx : x ∈ C) : -x ∈ C := by
    have h := Set.mem_pi.mp hx
    apply Set.mem_pi.mpr
    intro i hi
    exact (abs_lt.mp (by simpa only [Pi.neg_apply, abs_neg] using
      (abs_lt.mpr (h i hi) : |x i| < 1)))
  have cube_convex : Convex ℝ C := convex_pi (fun _ _ => convex_Ioo _ _)
  have cube_measure : volume C = 8 := by
    change volume (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-1 : ℝ) 1)) = 8
    rw [Real.volume_pi_Ioo]
    norm_num [Fin.prod_univ_three]
  have bmat : Matrix.of b = D.transpose := by
    ext i j
    exact b_apply i j
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) <
      volume C := by
    rw [ZSpan.volume_fundamentalDomain, bmat, Matrix.det_transpose, cube_measure,
      Module.finrank_pi]
    have h : ENNReal.ofReal |D.det| < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact hsmall
    have hpow : (2 : ℝ≥0∞) ^ 3 = 8 := by norm_num
    simpa [Fintype.card_fin, hpow, mul_comm] using
      ENNReal.mul_lt_mul_right (by norm_num : (8 : ℝ≥0∞) ≠ 0)
        (by norm_num : (8 : ℝ≥0∞) ≠ ⊤) h
  let : Countable ↥(Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable ↥(Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hxC⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) cube_symm cube_convex hvol
  have hspan : (x : Fin 3 → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.property
  choose z hz using (b.mem_span_iff_repr_mem ℤ _).mp hspan
  have hreconstruct : D *ᵥ (fun j => (z j : ℝ)) = (x : Fin 3 → ℝ) := by
    calc
      _ = ∑ i : Fin 3, ((z i : ℝ)) • b i := by
        ext i
        simp [Matrix.mulVec, dotProduct, b_apply, mul_comm]
      _ = ∑ i : Fin 3, b.repr (x : Fin 3 → ℝ) i • b i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hz i]
        rfl
      _ = _ := b.sum_repr _
  refine ⟨z, ?_, ?_⟩
  · intro h
    apply hx0
    apply Subtype.ext
    change (x : Fin 3 → ℝ) = 0
    have hcast : (fun i => (z i : ℝ)) = 0 := by funext i; simp [h]
    rw [← hreconstruct, hcast, Matrix.mulVec_zero]
  · intro i
    rw [hreconstruct]
    exact abs_lt.mpr (Set.mem_pi.mp hxC i (Set.mem_univ i))

private def reference : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private def innerBox : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 1, 0], ![1, -1, 0], ![0, 0, 2]]

private theorem innerBox_det : innerBox.det = -4 := by
  rw [Matrix.det_fin_three]
  norm_num [innerBox]

private def signValue (b : Bool) : ℝ := if b then 1 else -1

private theorem cornerDifference (a b c : Bool) :
    ∃ u v : Fin 4, innerBox *ᵥ ![signValue a, signValue b, signValue c] =
      reference u - reference v := by
  let u : Fin 4 := if a then (if b then (if c then 0 else 1) else
    (if c then 0 else 2)) else (if b then (if c then 3 else 1) else (if c then 3 else 2))
  let v : Fin 4 := if a then (if b then (if c then 2 else 3) else
    (if c then 1 else 3)) else (if b then (if c then 2 else 0) else (if c then 1 else 0))
  refine ⟨u, v, ?_⟩
  funext i
  cases a <;> cases b <;> cases c <;> fin_cases i <;>
    norm_num [u, v, innerBox, reference, signValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem vertices_eq (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) (u : Fin 4) :
    RegularTetVertices R t u = (R *ᵥ reference u) + t := by
  funext i
  fin_cases u <;> simp [RegularTetVertices, reference, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem boxTranslationsOverlap (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R.det = 1) (t x : Fin 3 → ℝ) (hx : ∀ i, |x i| < 1) :
    ¬ SeparatingPlane3D (RegularTetVertices R t)
      (RegularTetVertices R (t + ((R * innerBox) *ᵥ x))) := by
  rintro ⟨n, c, ⟨i, hn⟩, hA, hB⟩
  let S := R * innerBox
  let w := n ᵥ* S
  have hSdet : S.det = -4 := by simp [S, Matrix.det_mul, hR, innerBox_det]
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr (by rw [hSdet]; norm_num)
  have hw : w ≠ 0 := by
    intro hw0
    have heq : w ᵥ* S⁻¹ = n := by
      change (n ᵥ* S) ᵥ* S⁻¹ = n
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hS, Matrix.vecMul_one]
    rw [hw0, Matrix.zero_vecMul] at heq
    exact hn (by rw [← heq]; rfl)
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! hzero
    exact hw (funext hzero)
  let q := fun i => signValue (decide (0 ≤ w i))
  have better (k : Fin 3) (hk : w k ≠ 0) : w k * x k < w k * q k := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hx k)
    by_cases hs : 0 ≤ w k
    · rw [show q k = 1 by simp [q, signValue, hs]]
      exact mul_lt_mul_of_pos_left hhi (lt_of_le_of_ne hs (Ne.symm hk))
    · rw [show q k = -1 by simp [q, signValue, hs]]
      exact mul_lt_mul_of_neg_left hlo (lt_of_not_ge hs)
  have hstrict : dotProduct w x < dotProduct w q := by
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hk : w k = 0
      · simp [hk]
      · exact (better k hk).le
    · exact ⟨j, Finset.mem_univ j, better j hj⟩
  obtain ⟨u, v, hcorner⟩ := cornerDifference (decide (0 ≤ w 0))
    (decide (0 ≤ w 1)) (decide (0 ≤ w 2))
  have hq : (![signValue (decide (0 ≤ w 0)), signValue (decide (0 ≤ w 1)),
      signValue (decide (0 ≤ w 2))] : Fin 3 → ℝ) = q := by
    funext k
    fin_cases k <;> rfl
  rw [hq] at hcorner
  have hq' : S *ᵥ q = (R *ᵥ reference u) - (R *ᵥ reference v) := by
    change (R * innerBox) *ᵥ q = (R *ᵥ reference u) - (R *ᵥ reference v)
    rw [← Matrix.mulVec_mulVec, hcorner, Matrix.mulVec_sub]
  have hab := (hA u).trans (hB v)
  change dotProduct n _ ≤ dotProduct n _ at hab
  rw [vertices_eq, vertices_eq] at hab
  change dotProduct n ((R *ᵥ reference u) + t) ≤
    dotProduct n ((R *ᵥ reference v) + (t + S *ᵥ x)) at hab
  change dotProduct (n ᵥ* S) x < dotProduct (n ᵥ* S) q at hstrict
  rw [← Matrix.dotProduct_mulVec n S x, ← Matrix.dotProduct_mulVec n S q, hq',
    dotProduct_sub] at hstrict
  simp only [dotProduct_add] at hab
  linarith

/-- The inscribed determinant-four box yields the sufficient upper bound 2/3
for the locked single-orientation lattice case. -/
theorem m1_bravais_hoylman_tet_ok : SingleTetrahedronBravaisHoylmanEliminatorSpec := by
  intro L rot tr hL hrot hsep
  have hdet : (4 : ℝ) ≤ |L.det| := by
    by_contra! hsmall
    let S := rot 0 * innerBox
    let D := S⁻¹ * L
    have hSdet : S.det = -4 := by simp [S, Matrix.det_mul, (hrot 0).2, innerBox_det]
    have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr (by rw [hSdet]; norm_num)
    have hSD : S * D = L := by
      change S * (S⁻¹ * L) = L
      rw [← mul_assoc, Matrix.mul_nonsing_inv _ hS, one_mul]
    have hmul : S.det * D.det = L.det := by rw [← Matrix.det_mul, hSD]
    have hDne : D.det ≠ 0 := by
      intro hzero
      simp [hzero] at hmul
      simp [← hmul] at hL
    have hDsmall : |D.det| < 1 := by
      have h := congrArg abs hmul
      rw [abs_mul, hSdet] at h
      norm_num at h
      linarith
    obtain ⟨z, hz, hbound⟩ := smallCubeLatticeVector D hDne hDsmall
    have hshift : S *ᵥ (D *ᵥ (fun i => (z i : ℝ))) = L *ᵥ (fun i => (z i : ℝ)) := by
      rw [Matrix.mulVec_mulVec, hSD]
    apply boxTranslationsOverlap (rot 0) (hrot 0).2 (tr 0) _ hbound
    rw [show rot 0 * innerBox = S from rfl, hshift]
    exact hsep 0 0 z (Or.inr hz)
  apply (div_le_iff₀ hL).mpr
  nlinarith

#print axioms m1_bravais_hoylman_tet_ok

end RegularTetrahedronPackDag.SingleTetrahedronBravaisHoylmanEliminator
