import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-chebyshev-lcm-primorial-excess-n19` — Prime Distribution · Chebyshev ψ − θ Ratios):
    Chebyshev Prime-Power Excess Ratio exp(ψ(19) − θ(19)) / 19.
    Exact exponential Chebyshev prime-power excess ratio lcm(1..19) / (19 · 19#) = 24/19 measuring higher prime-power contributions p^k (k ≥ 2) up to N = 19. -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 19).lcm id : ℕ) : ℝ) ≤
    C * (19 : ℝ) * (((∏ p ∈ (Finset.Icc 1 19).filter Nat.Prime, p) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem lcm_value :
    (Finset.Icc (1 : ℕ) 19).lcm id = 232792560 := by decide

private theorem prime_product_value :
    (∏ p ∈ (Finset.Icc (1 : ℕ) 19).filter Nat.Prime, p) = 9699690 := by decide

theorem target_bound : target_pred (24/19 : ℝ) := by
  unfold target_pred
  rw [lcm_value, prime_product_value]
  norm_num

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (24/19 : ℝ) ≤ C := by
  unfold target_pred at h
  rw [lcm_value, prime_product_value] at h
  norm_num at h
  linarith only [h]
end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
