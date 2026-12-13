import SmaleMeanValueDag.Specs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SmaleMeanValueDag.DegreeTwoAndThreeSmaleMeanValueEliminator

open Polynomial
open scoped Polynomial

private theorem quadraticForm (P : ℂ[X]) (hdeg : P.natDegree = 2) (hmonic : P.Monic)
    (hzero : P.eval 0 = 0) : P = X ^ 2 + C (P.coeff 1) * X := by
  have hlead : P.coeff 2 = 1 := hdeg ▸ hmonic.coeff_natDegree
  have hconst : P.coeff 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using hzero
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp [hdeg, Finset.sum_range_succ, hlead, hconst]
  ring

private theorem cubicForm (P : ℂ[X]) (hdeg : P.natDegree = 3) (hmonic : P.Monic)
    (hzero : P.eval 0 = 0) : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X := by
  have hlead : P.coeff 3 = 1 := hdeg ▸ hmonic.coeff_natDegree
  have hconst : P.coeff 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using hzero
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp [hdeg, Finset.sum_range_succ, hlead, hconst]
  ring

private theorem quadraticCase (b : ℂ) (hb : b ≠ 0) :
    let P : ℂ[X] := X ^ 2 + C b * X
    ∃ u : ℂ, P.derivative.eval u = 0 ∧ u ≠ 0 ∧
      ‖P.eval u / u‖ ≤ (1 / 2 : ℝ) * ‖P.derivative.eval 0‖ := by
  dsimp only
  let u : ℂ := -b / 2
  have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) (by norm_num)
  refine ⟨u, ?_, hu, ?_⟩
  · simp [derivative_add, derivative_mul, u]
    ring
  · have hval : ((X ^ 2 + C b * X : ℂ[X]).eval u / u) = b / 2 := by
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
      apply (div_eq_iff hu).2
      dsimp [u]
      ring
    rw [hval]
    simp [derivative_add, derivative_mul]
    linarith

private theorem cubicDerivative (a b z : ℂ) :
    ((X ^ 3 + C a * X ^ 2 + C b * X : ℂ[X]).derivative.eval z) =
      3 * z ^ 2 + 2 * a * z + b := by
  simp [derivative_add, derivative_mul]
  ring

private theorem cubicAtSmallerCritical (a b u v : ℂ)
    (hu : u ≠ 0) (ha : 2 * a = -3 * (u + v)) (hb : b = 3 * u * v)
    (hs : ‖u‖ ≤ ‖v‖) :
    let P : ℂ[X] := X ^ 3 + C a * X ^ 2 + C b * X
    P.derivative.eval u = 0 ∧ u ≠ 0 ∧
      ‖P.eval u / u‖ ≤ (2 / 3 : ℝ) * ‖P.derivative.eval 0‖ := by
  dsimp only
  refine ⟨?_, hu, ?_⟩
  · rw [cubicDerivative]
    linear_combination u * ha + hb
  · have hval : ((X ^ 3 + C a * X ^ 2 + C b * X : ℂ[X]).eval u / u) =
        u * (3 * v - u) / 2 := by
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
      apply (div_eq_iff hu).2
      linear_combination u ^ 2 / 2 * ha + u * hb
    rw [hval, cubicDerivative]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, norm_div, norm_mul,
      Complex.norm_two]
    have hTri : ‖3 * v - u‖ ≤ 4 * ‖v‖ := by
      have h := norm_sub_le (3 * v : ℂ) u
      rw [norm_mul, Complex.norm_ofNat] at h
      linarith only [h, hs]
    have hMul := mul_le_mul_of_nonneg_left hTri (norm_nonneg u)
    rw [hb]
    simp only [norm_mul, Complex.norm_ofNat]
    linarith only [hMul]

private theorem cubicCase (a b : ℂ) (hb : b ≠ 0) :
    let P : ℂ[X] := X ^ 3 + C a * X ^ 2 + C b * X
    ∃ u : ℂ, P.derivative.eval u = 0 ∧ u ≠ 0 ∧
      ‖P.eval u / u‖ ≤ (2 / 3 : ℝ) * ‖P.derivative.eval 0‖ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 3 * b) (by decide : 0 < 2)
  let u : ℂ := (-a + s) / 3
  let v : ℂ := (-a - s) / 3
  have hsum : 2 * a = -3 * (u + v) := by dsimp [u, v]; ring
  have hprod : b = 3 * u * v := by
    dsimp [u, v]
    linear_combination hs / 3
  have hu : u ≠ 0 := by
    intro he
    exact hb (by simpa [he] using hprod)
  have hv : v ≠ 0 := by
    intro he
    exact hb (by simpa [he] using hprod)
  rcases le_total ‖u‖ ‖v‖ with he | he
  · exact ⟨u, cubicAtSmallerCritical a b u v hu hsum hprod he⟩
  · exact ⟨v, cubicAtSmallerCritical a b v u hv (by simpa only [add_comm v u] using hsum)
      (by linear_combination hprod) he⟩

theorem deg23_smale_mv_ok : SmaleMeanValueDag.Specs.DegreeTwoAndThreeSmaleMeanValueEliminatorSpec := by
  intro d P hd2 hd3 hdeg hmonic hzero hder
  rcases (show d = 2 ∨ d = 3 by omega) with hd | hd
  · rw [hd] at hdeg ⊢
    let b := P.coeff 1
    have hP : P = X ^ 2 + C b * X := quadraticForm P hdeg hmonic hzero
    have hb : b ≠ 0 := by simpa [hP, derivative_add, derivative_mul] using hder
    rw [hP]
    simpa only [show (2 - 1 : ℕ) = 1 by decide, Nat.cast_ofNat, Nat.cast_one] using
      quadraticCase b hb
  · rw [hd] at hdeg ⊢
    let a := P.coeff 2
    let b := P.coeff 1
    have hP : P = X ^ 3 + C a * X ^ 2 + C b * X := cubicForm P hdeg hmonic hzero
    have hb : b ≠ 0 := by simpa [hP, cubicDerivative] using hder
    rw [hP]
    simpa only [show (3 - 1 : ℕ) = 2 by decide, Nat.cast_ofNat] using cubicCase a b hb

end SmaleMeanValueDag.DegreeTwoAndThreeSmaleMeanValueEliminator
