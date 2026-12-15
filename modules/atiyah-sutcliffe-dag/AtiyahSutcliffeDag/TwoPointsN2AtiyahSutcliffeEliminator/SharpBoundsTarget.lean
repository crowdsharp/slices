import AtiyahSutcliffeDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AtiyahSutcliffeDag.TwoPointsN2AtiyahSutcliffeEliminator
open Specs

private theorem spinor_det_ne_zero (d : Fin 3 → ℝ) (hd : ∃ i, d i ≠ 0) :
    let u := SpinorDir d
    let v := SpinorDir (fun i => - d i)
    u.1 * v.2 - u.2 * v.1 ≠ 0 := by
  let r := Real.sqrt (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)
  let z : ℂ := ⟨d 0, d 1⟩
  have hrad : 0 < d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    obtain ⟨i, hi⟩ := hd
    fin_cases i
    · have h := sq_pos_of_ne_zero (show d 0 ≠ 0 from hi)
      linarith only [h, sq_nonneg (d 1), sq_nonneg (d 2)]
    · have h := sq_pos_of_ne_zero (show d 1 ≠ 0 from hi)
      linarith only [sq_nonneg (d 0), h, sq_nonneg (d 2)]
    · have h := sq_pos_of_ne_zero (show d 2 ≠ 0 from hi)
      linarith only [sq_nonneg (d 0), sq_nonneg (d 1), h]
  have hr : 0 < r := Real.sqrt_pos.2 hrad
  have hsq : r ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := Real.sq_sqrt hrad.le
  let u : ℂ × ℂ := if d 2 + r ≠ 0 then (↑(d 2 + r), z) else (0, 1)
  let v : ℂ × ℂ := if -d 2 + r ≠ 0 then (↑(-d 2 + r), -z) else (0, 1)
  have hu : SpinorDir d = u := rfl
  have hv : SpinorDir (fun i => -d i) = v := by
    simp only [SpinorDir, neg_sq, r, v]
    rfl
  change (SpinorDir d).1 * (SpinorDir (fun i => -d i)).2 -
    (SpinorDir d).2 * (SpinorDir (fun i => -d i)).1 ≠ 0
  rw [hu, hv]
  by_cases hp : d 2 + r ≠ 0 <;> by_cases hm : -d 2 + r ≠ 0
  · simp only [u, v, ite_eq_left hp, ite_eq_left hm, Complex.ofReal_add, Complex.ofReal_neg]
    have hz : z ≠ 0 := by
      intro hz
      have hx : d 0 = 0 := congrArg Complex.re hz
      have hy : d 1 = 0 := congrArg Complex.im hz
      have hc : (d 2 + r) * (-d 2 + r) = 0 := by nlinarith only [hsq, hx, hy]
      exact (mul_ne_zero hp hm) hc
    have hR : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hdet :
        ((d 2 : ℂ) + (r : ℂ)) * -z - z * (-(d 2 : ℂ) + (r : ℂ)) =
          -(2 * (r : ℂ) * z) := by ring
    rw [hdet]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hR) hz)
  · simp only [u, v, ite_eq_left hp, ite_eq_right hm, mul_one, mul_zero, sub_zero]
    exact_mod_cast hp
  · simp only [u, v, ite_eq_right hp, ite_eq_left hm, zero_mul, one_mul, zero_sub, neg_ne_zero]
    exact_mod_cast hm
  · exact (hr.ne' (by linarith only [not_ne_iff.mp hp, not_ne_iff.mp hm])).elim

private noncomputable def linear (uv : ℂ × ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C uv.1 * MvPolynomial.X 0 + MvPolynomial.C uv.2 * MvPolynomial.X 1

theorem n2_atiyah_sutcliffe_ok : TwoPointsN2AtiyahSutcliffeEliminatorSpec := by
  classical
  intro x hx P c h i
  let d (j : Fin 3) := x 1 j - x 0 j
  let u := SpinorDir d
  let v := SpinorDir (fun j => -d j)
  have hn : ∃ j, d j ≠ 0 := by
    by_contra! hzero
    have he : x 1 = x 0 := funext fun j => sub_eq_zero.mp (hzero j)
    exact (show (1 : Fin 2) ≠ 0 by decide) (hx he)
  have hdet := spinor_det_ne_zero d hn
  have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have p0 : P 0 = linear u := by simp only [P, h0, Finset.prod_singleton, linear, u, d]
  have p1 : P 1 = linear v := by
    simp only [P, h1, Finset.prod_singleton, linear, v, d, neg_sub]
  rw [Fin.sum_univ_two, p0, p1] at h
  let w₀ : Fin 2 → ℂ := fun j => if j = 0 then 1 else 0
  let w₁ : Fin 2 → ℂ := fun j => if j = 1 then 1 else 0
  have h₀ : c 0 * u.1 + c 1 * v.1 = 0 := by
    simpa [linear, w₀] using congrArg (fun p : MvPolynomial (Fin 2) ℂ => MvPolynomial.eval w₀ p) h
  have h₁ : c 0 * u.2 + c 1 * v.2 = 0 := by
    simpa [linear, w₁] using congrArg (fun p : MvPolynomial (Fin 2) ℂ => MvPolynomial.eval w₁ p) h
  have hc₀ : c 0 * (u.1 * v.2 - u.2 * v.1) = 0 := calc
    _ = (c 0 * u.1 + c 1 * v.1) * v.2 - (c 0 * u.2 + c 1 * v.2) * v.1 := by ring
    _ = 0 := by rw [h₀, h₁, zero_mul, zero_mul, sub_zero]
  have hc₁ : c 1 * (u.1 * v.2 - u.2 * v.1) = 0 := calc
    _ = u.1 * (c 0 * u.2 + c 1 * v.2) - u.2 * (c 0 * u.1 + c 1 * v.1) := by ring
    _ = 0 := by rw [h₀, h₁, mul_zero, mul_zero, sub_zero]
  fin_cases i
  · exact (mul_eq_zero.mp hc₀).resolve_right hdet
  · exact (mul_eq_zero.mp hc₁).resolve_right hdet

#print axioms n2_atiyah_sutcliffe_ok
end AtiyahSutcliffeDag.TwoPointsN2AtiyahSutcliffeEliminator
