import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Carmichael–Mason `L²` Polynomial Root Bound:
    if `z^n + ∑_{k<n} a_k z^k = 0`, then `‖z‖ ≤ C · √(1 + ∑ ‖a_k‖²)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℂ) (z : ℂ),
    z ^ n + (∑ k : Fin n, a k * z ^ k.1) = 0 →
    ‖z‖ ≤ C * Real.sqrt (1 + ∑ k : Fin n, ‖a k‖ ^ 2)

end SharpBounds

namespace SharpBounds

private theorem geom (r : ℝ) (n : ℕ) :
    (∑ k : Fin n, r^k.val)*(r-1) = r^n-1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => r^k)]
  exact geom_sum_mul r n

private theorem root_triangle {n : ℕ} {a : Fin n → ℂ} {z : ℂ}
    (h : z^n + (∑ k : Fin n, a k * z^k.val)=0) :
    ‖z‖^n ≤ ∑ k : Fin n, ‖a k‖*‖z‖^k.val := by
  have he : z^n = -(∑ k : Fin n, a k*z^k.val) := eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm he
  rw [norm_pow,norm_neg] at hn
  rw [hn]
  simpa only [norm_mul,norm_pow] using norm_sum_le Finset.univ (fun k : Fin n => a k*z^k.val)

theorem target_bound : target_pred (1) := by
  intro n a z hroot
  rw [one_mul]
  let r := ‖z‖
  let A := ∑ k : Fin n, ‖a k‖^2
  change r ≤ Real.sqrt (1+A)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun k _ => sq_nonneg ‖a k‖)
  apply Real.le_sqrt_of_sq_le
  by_contra! hr
  have hpos : 0 < r^2-1 := by linarith
  have hnorm := root_triangle hroot
  have hsq := pow_le_pow_left₀ (show 0 ≤ r^n by positivity) hnorm 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin n => ‖a k‖) (fun k => r^k.val)
  have hre (k : ℕ) : (r^k)^2 = (r^2)^k := by rw [← pow_mul,← pow_mul,mul_comm k 2]
  have h : (r^2)^n ≤ A*(∑ k : Fin n, (r^2)^k.val) := by
    change (r^n)^2 ≤ _ at hsq
    rw [hre] at hsq
    apply hsq.trans
    simpa only [hre] using hc
  have hg := mul_le_mul_of_nonneg_right h hpos.le
  rw [mul_assoc,geom] at hg
  have hrpow : 0 < (r^2)^n := pow_pos (by linarith) n
  nlinarith only [hg,hA,mul_pos (show 0 < r^2-1-A by linarith) hrpow]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
