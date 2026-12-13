import EfronSteinVarianceDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EfronSteinVarianceDag.HypercubeEfronSteinJackknifeWitness

open Finset

private theorem sum_cube_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    (∑ x, g x) = (∑ z, g (Fin.cons false z)) + (∑ z, g (Fin.cons true z)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp g, Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply, Fintype.univ_bool, add_comm]

private def Energy {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  ∑ x : Fin n → Bool, (f x - f (Function.update x i (!x i))) ^ 2

private theorem raw (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    4 * ((2 : ℝ) ^ n * (∑ x, (f x) ^ 2) - (∑ x, f x) ^ 2) ≤
      (2 : ℝ) ^ n * ∑ i, Energy f i := by
  induction n with
  | zero =>
    have h : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [mem_univ, mem_singleton, true_iff]
      exact funext fun i => Fin.elim0 i
    simp
  | succ n ih =>
    let f₀ (x : Fin n → Bool) := f (Fin.cons false x)
    let f₁ (x : Fin n → Bool) := f (Fin.cons true x)
    let g (x : Fin n → Bool) := f₀ x + f₁ x
    let d := ∑ x, (f₀ x - f₁ x) ^ 2
    have hd : Energy f 0 = 2 * d := by
      rw [Energy, sum_cube_succ]
      simp only [Fin.cons_zero, Bool.not_false, Bool.not_true, Fin.update_cons_zero]
      change (∑ x, (f₀ x - f₁ x) ^ 2) + (∑ x, (f₁ x - f₀ x) ^ 2) = _
      simp only [show ∀ x, (f₁ x - f₀ x) ^ 2 = (f₀ x - f₁ x) ^ 2 by intro x; ring]
      exact (two_mul d).symm
    have hsucc (i : Fin n) : Energy f i.succ = Energy f₀ i + Energy f₁ i := by
      rw [Energy, sum_cube_succ]
      simp only [Fin.cons_succ, ← Fin.cons_update]
      rfl
    have hsum : (∑ x, f x) = ∑ x, g x := by
      rw [sum_cube_succ]
      exact (sum_add_distrib (f := f₀) (g := f₁)).symm
    have hsq : 2 * (∑ x, (f x) ^ 2) = (∑ x, (g x) ^ 2) + d := by
      rw [sum_cube_succ]
      change 2 * ((∑ x, (f₀ x) ^ 2) + (∑ x, (f₁ x) ^ 2)) = _
      simp only [d, mul_add, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by dsimp [g]; ring
    have hg (i : Fin n) : Energy g i ≤ 2 * (Energy f₀ i + Energy f₁ i) := by
      simp only [Energy, mul_add, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      dsimp only [g]
      nlinarith only [sq_nonneg ((f₀ x - f₀ (Function.update x i (!x i))) -
        (f₁ x - f₁ (Function.update x i (!x i))))]
    have hbound : (∑ i, Energy g i) ≤ 2 * ∑ i, (Energy f₀ i + Energy f₁ i) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => hg i
    rw [pow_succ, hsum, Fin.sum_univ_succ, hd]
    simp_rw [hsucc]
    have he := mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ (2 : ℝ) ^ n from by positivity)
    have hmass := congrArg (fun x => (2 : ℝ) ^ n * x) hsq
    linarith only [ih g, he, hmass]

theorem hypercube_efron_stein_ok : Specs.HypercubeEfronSteinJackknifeWitnessSpec := by
  intro n f
  let N : ℝ := 2 ^ n
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have h := mul_le_mul_of_nonneg_left (raw n f)
    (show 0 ≤ (1 : ℝ) / (4 * N ^ 2) from by positivity)
  change _ ≤ (1 / 4 : ℝ) * ∑ i, (1 / N) * Energy f i
  rw [← mul_sum]
  convert h using 1
  · field_simp
    ring
  · field_simp
    ring

#print axioms hypercube_efron_stein_ok
end EfronSteinVarianceDag.HypercubeEfronSteinJackknifeWitness
