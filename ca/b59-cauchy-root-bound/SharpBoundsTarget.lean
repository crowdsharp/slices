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

/-- Airtight Mathlib-bound spec for Cauchy's Polynomial Root Bound:
    if `z^n + ∑_{k<n} a_k z^k = 0` and `∀ k, ‖a_k‖ ≤ M`, then `‖z‖ ≤ C · (1 + M)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℂ) (z : ℂ) (M : ℝ),
    0 ≤ M → (∀ k, ‖a k‖ ≤ M) →
    z ^ n + (∑ k : Fin n, a k * z ^ k.1) = 0 →
    ‖z‖ ≤ C * (1 + M)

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
  intro n a z M hM ha hroot
  rw [one_mul]
  let r := ‖z‖
  change r ≤ 1+M
  by_contra! hr
  have hr1 : 0 < r-1 := by linarith
  have hpos : 0 < r := by linarith
  have hnorm : r^n ≤ M*(∑ k : Fin n, r^k.val) := by
    apply (root_triangle hroot).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (ha k) (pow_nonneg hpos.le _))
  have h := mul_le_mul_of_nonneg_right hnorm hr1.le
  rw [mul_assoc,geom] at h
  nlinarith only [h,hM,mul_pos (show 0 < r-1-M by linarith) (pow_pos hpos n)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
