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

/-- Airtight Mathlib-bound spec for Fujiwara's Polynomial Root Bound:
    if `z^n + ∑_{k<n} a_k z^k = 0` and `∀ k, ‖a_k‖ ≤ R^(n - k)`, then `‖z‖ ≤ C · R` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℂ) (z : ℂ) (R : ℝ),
    0 < R → (∀ k : Fin n, ‖a k‖ ≤ R ^ (n - k.1)) →
    z ^ n + (∑ k : Fin n, a k * z ^ k.1) = 0 →
    ‖z‖ ≤ C * R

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

theorem target_bound : target_pred (2) := by
  intro n a z R hR ha hroot
  let r := ‖z‖/R
  have hz : ‖z‖ = R*r := by dsimp [r]; field_simp
  by_contra! hr
  have hr' : 2 < r := (lt_div_iff₀ hR).mpr hr
  have hr0 : 0 < r := by linarith
  have hn : ‖z‖^n ≤ R^n*(∑ k : Fin n, r^k.val) := by
    apply (root_triangle hroot).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc
      _ ≤ R^(n-k.val)*‖z‖^k.val := mul_le_mul_of_nonneg_right (ha k) (by positivity)
      _ = R^n*r^k.val := by
        rw [hz,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel k.isLt.le]
  rw [hz,mul_pow] at hn
  have hdiv := le_of_mul_le_mul_left hn (pow_pos hR n)
  have h := mul_le_mul_of_nonneg_right hdiv (show 0 ≤ r-1 by linarith)
  rw [geom] at h
  nlinarith only [h,mul_pos (show 0 < r-2 by linarith) (pow_pos hr0 n)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
