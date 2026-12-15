import KellerJacobianDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace KellerJacobianDag.DimTwoDruzkowskiCubicEliminator
open Specs

theorem dim2_druzkowski_ok : DimTwoDruzkowskiCubicEliminatorSpec := by
  intro A hA
  unfold HasUnitCubicJacobian at hA
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  let detA := a*d - b*c
  let L (u v : ℝ) := a*u + b*v
  let R (u v : ℝ) := c*u + d*v
  have hJ (u v : ℝ) :
      3 * (a * L u v ^ 2 + d * R u v ^ 2) +
        9 * detA * L u v ^ 2 * R u v ^ 2 = 0 := by
    let x : Fin 2 → ℝ := Fin.cases u (fun _ => v)
    let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      (if i = j then 1 else 0) + 3 * (∑ k, A i k * x k)^2 * A i j
    have h : M.det = 1 := hA x
    rw [Matrix.det_fin_two M] at h
    have hx0 : x 0 = u := rfl
    have hx1 : x 1 = v := rfl
    simp only [M, Fin.sum_univ_two, hx0, hx1] at h
    norm_num at h
    dsimp [detA,L,R,a,b,c,d]
    linear_combination h
  have h4 (u v : ℝ) : 108 * detA * L u v ^ 2 * R u v ^ 2 = 0 := by
    have h := hJ (2*u) (2*v)
    dsimp [L,R] at h ⊢
    have h' := hJ u v
    dsimp [L,R] at h'
    linear_combination h - 4*h'
  have hdet : detA = 0 := by
    have hl : L (d-b) (a-c) = detA := by dsimp [L,detA]; ring
    have hr : R (d-b) (a-c) = detA := by dsimp [R,detA]; ring
    have h := h4 (d-b) (a-c)
    rw [hl,hr] at h
    by_contra hn
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn)
      (pow_ne_zero 2 hn)) (pow_ne_zero 2 hn)) h
  have h2 (u v : ℝ) : a * L u v ^ 2 + d * R u v ^ 2 = 0 := by
    have h := hJ u v
    rw [hdet, mul_zero, zero_mul, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hor (u v : ℝ) : b * R u v - d * L u v = 0 := by
    dsimp [L,R]
    linear_combination -u * hdet
  have hol (u v : ℝ) : c * L u v - a * R u v = 0 := by
    dsimp [L,R]
    linear_combination -v * hdet
  have hL (u v : ℝ) : a * L u v ^ 3 + b * R u v ^ 3 = 0 := by
    linear_combination (L u v) * h2 u v + (R u v)^2 * hor u v
  have hR (u v : ℝ) : c * L u v ^ 3 + d * R u v ^ 3 = 0 := by
    linear_combination (R u v) * h2 u v + (L u v)^2 * hol u v
  intro x y h
  have hc0 : x 0 + L (x 0) (x 1) ^ 3 = y 0 + L (y 0) (y 1) ^ 3 := by
    simpa [druzkowskiMap, Fin.sum_univ_two, L, a, b] using congrFun h (0 : Fin 2)
  have hc1 : x 1 + R (x 0) (x 1) ^ 3 = y 1 + R (y 0) (y 1) ^ 3 := by
    simpa [druzkowskiMap, Fin.sum_univ_two, R, c, d] using congrFun h (1 : Fin 2)
  have hrow0 : L (x 0) (x 1) = L (y 0) (y 1) := by
    calc
      L (x 0) (x 1) = a*(x 0 + L (x 0) (x 1)^3) + b*(x 1 + R (x 0) (x 1)^3) := by
        nth_rewrite 1 [show L (x 0) (x 1) = a*x 0 + b*x 1 from rfl]
        linear_combination -hL (x 0) (x 1)
      _ = L (y 0) (y 1) := by
        rw [hc0, hc1]
        nth_rewrite 2 [show L (y 0) (y 1) = a*y 0 + b*y 1 from rfl]
        linear_combination hL (y 0) (y 1)
  have hrow1 : R (x 0) (x 1) = R (y 0) (y 1) := by
    calc
      R (x 0) (x 1) = c*(x 0 + L (x 0) (x 1)^3) + d*(x 1 + R (x 0) (x 1)^3) := by
        nth_rewrite 1 [show R (x 0) (x 1) = c*x 0 + d*x 1 from rfl]
        linear_combination -hR (x 0) (x 1)
      _ = R (y 0) (y 1) := by
        rw [hc0, hc1]
        nth_rewrite 2 [show R (y 0) (y 1) = c*y 0 + d*y 1 from rfl]
        linear_combination hR (y 0) (y 1)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [hrow0] at hc0
    exact add_right_cancel hc0
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [hrow1] at hc1
    exact add_right_cancel hc1

#print axioms dim2_druzkowski_ok
end KellerJacobianDag.DimTwoDruzkowskiCubicEliminator
