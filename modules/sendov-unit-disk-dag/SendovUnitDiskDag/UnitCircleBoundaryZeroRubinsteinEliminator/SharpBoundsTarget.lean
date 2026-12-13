import SendovUnitDiskDag.Specs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SendovUnitDiskDag.UnitCircleBoundaryZeroRubinsteinEliminator

open Polynomial
open scoped Polynomial

private theorem boundaryReciprocalLower {a x : ℂ} (ha : ‖a‖ = 1) (hx : ‖x‖ ≤ 1)
    (hne : a - x ≠ 0) : (1 / 2 : ℝ) ≤ (a * (a - x)⁻¹).re := by
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by
    nlinarith only [hx, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]
  have he := Complex.normSq_sub a (a - x)
  rw [sub_sub_cancel] at he
  simp only [Complex.normSq_eq_norm_sq, ha, one_pow] at he
  have hquot : (a * (a - x)⁻¹).re =
      (a * (starRingEnd ℂ) (a - x)).re / Complex.normSq (a - x) := by
    rw [Complex.inv_def, ← mul_assoc, div_eq_mul_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hquot, Complex.normSq_eq_norm_sq]
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hne) 2)).mpr
  linarith only [he, hx2]

private theorem boundaryReciprocalUpper {a v : ℂ} (ha : ‖a‖ = 1) (hv : 1 < ‖v‖) :
    (a * v⁻¹).re < 1 := by
  calc
    _ ≤ ‖a * v⁻¹‖ := Complex.re_le_norm _
    _ = ‖v‖⁻¹ := by rw [norm_mul, norm_inv, ha, one_mul]
    _ < 1 := inv_lt_one_of_one_lt₀ hv

private theorem evalLogDerivativeProd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : ι → ℂ) (a : ℂ) (hnz : ∀ i ∈ s, a - z i ≠ 0) :
    (∏ i ∈ s, (X - C (z i))).derivative.eval a =
      (∏ i ∈ s, (X - C (z i))).eval a * ∑ i ∈ s, (a - z i)⁻¹ := by
  rw [Polynomial.derivative_prod_finset]
  simp only [Polynomial.derivative_X_sub_C, mul_one]
  change Polynomial.evalRingHom a (∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (z j))) = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul s (fun j => a - z j) hi, mul_assoc,
    mul_inv_cancel₀ (hnz i hi), mul_one]

theorem boundary_zero_rubinstein_ok : SendovUnitDiskDag.Specs.UnitCircleBoundaryZeroRubinsteinEliminatorSpec := by
  intro n z w hn hz hder j hj
  let a := z j
  let Q : ℂ[X] := ∏ i ∈ Finset.univ.erase j, (X - C (z i))
  let P : ℂ[X] := (X - C a) * Q
  let R : ℂ[X] := ∏ r : Fin (n - 1), (X - C (w r))
  have hP : P = ∏ i : Fin n, (X - C (z i)) := by
    unfold P Q a
    rw [mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hDR : P.derivative = C (n : ℂ) * R := by
    apply Polynomial.funext
    intro u
    rw [hP, Polynomial.derivative_prod_finset]
    simp only [Polynomial.derivative_X_sub_C, mul_one]
    change Polynomial.evalRingHom u (∑ i : Fin n, ∏ k ∈ Finset.univ.erase i,
      (X - C (z k))) = _
    rw [map_sum]
    simpa only [R, Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul] using hder u
  have hP1 : P.derivative.eval a = Q.eval a := by
    simp [P, Polynomial.derivative_mul]
  have hP2 : P.derivative.derivative.eval a = 2 * Q.derivative.eval a := by
    simp [P, Polynomial.derivative_mul] <;> ring
  have h1 : Q.eval a = (n : ℂ) * R.eval a := by
    rw [← hP1, hDR, Polynomial.eval_mul, Polynomial.eval_C]
  have h2 : 2 * Q.derivative.eval a = (n : ℂ) * R.derivative.eval a := by
    rw [← hP2, hDR, Polynomial.derivative_mul]
    simp
  by_contra! hw
  have hfar (r : Fin (n - 1)) : 1 < ‖a - w r‖ := by
    simpa only [a, norm_sub_rev (z j) (w r)] using hw r
  have hRnz (r : Fin (n - 1)) : a - w r ≠ 0 :=
    norm_pos_iff.mp (lt_trans zero_lt_one (hfar r))
  have hR : R.eval a ≠ 0 := by
    simpa only [R, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] using Finset.prod_ne_zero_iff.mpr (fun r _ => hRnz r)
  have hQ : Q.eval a ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hR
  have hQnz (i : Fin n) (hi : i ∈ Finset.univ.erase j) : a - z i ≠ 0 := by
    intro he
    apply hQ
    simpa only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      using Finset.prod_eq_zero hi he
  have hLQ : Q.derivative.eval a =
      Q.eval a * ∑ i ∈ Finset.univ.erase j, (a - z i)⁻¹ :=
    evalLogDerivativeProd _ z a hQnz
  have hLR : R.derivative.eval a = R.eval a * ∑ r : Fin (n - 1), (a - w r)⁻¹ :=
    evalLogDerivativeProd _ w a (fun r _ => hRnz r)
  have hrec : 2 * (∑ i ∈ Finset.univ.erase j, (a - z i)⁻¹) =
      ∑ r : Fin (n - 1), (a - w r)⁻¹ := by
    apply mul_left_cancel₀ hQ
    calc
      _ = 2 * Q.derivative.eval a := by rw [hLQ]; ring
      _ = (n : ℂ) * R.derivative.eval a := h2
      _ = _ := by rw [hLR, ← mul_assoc, ← h1]
  have htwo (t : ℂ) : ((2 : ℂ) * t).re = 2 * t.re := by simp [Complex.mul_re]
  have hre := congrArg (fun t : ℂ => (a * t).re) hrec
  change (a * (2 * _)).re = (a * _).re at hre
  rw [mul_left_comm a (2 : ℂ)] at hre
  simp only [htwo] at hre
  simp only [Finset.mul_sum, Complex.re_sum] at hre
  rw [← Finset.mul_sum] at hre
  have hlow : (↑(n - 1 : ℕ) : ℝ) * (1 / 2) ≤
      ∑ i ∈ Finset.univ.erase j, (a * (a - z i)⁻¹).re := by
    have hs := Finset.sum_le_sum (s := Finset.univ.erase j)
      (fun i hi => boundaryReciprocalLower hj (hz i) (hQnz i hi))
    simpa only [Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] using hs
  have hupp : (∑ r : Fin (n - 1), (a * (a - w r)⁻¹).re) < (↑(n - 1 : ℕ) : ℝ) := by
    have hs := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Fin (n - 1))))
      (g := fun _ => (1 : ℝ))
      (fun r _ => le_of_lt (boundaryReciprocalUpper hj (hfar r)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _, boundaryReciprocalUpper hj (hfar _)⟩
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one] using hs
  linarith only [hlow, hupp, hre]

end SendovUnitDiskDag.UnitCircleBoundaryZeroRubinsteinEliminator
