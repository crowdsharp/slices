import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt

namespace SharpBounds

/-- Sharp central binomial upper bound: `choose (2n) n ≤ C * 4^n / √(3n + 1)` for all `n ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (Nat.choose (2 * n) n : ℝ) ≤ C * ((4 : ℝ) ^ n / Real.sqrt (3 * (n : ℝ) + 1))

end SharpBounds

namespace SharpBounds

private theorem centralSquare (n : ℕ) :
    ((Nat.centralBinom n : ℝ)^2) * (3*(n:ℝ)+1) ≤ (16:ℝ)^n := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have hc : ((n:ℝ)+1) * (Nat.centralBinom (n+1):ℝ) =
        2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have ht : 4*(2*(n:ℝ)+1)^2*(3*(n:ℝ)+4) ≤
        16*((n:ℝ)+1)^2*(3*(n:ℝ)+1) := by nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < ((n:ℝ)+1)^2 by positivity)).mp
    calc
      _ = (((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ))^2*(3*(n:ℝ)+4) := by
        rw [Nat.cast_succ]
        ring
      _ = (Nat.centralBinom n:ℝ)^2 * (4*(2*(n:ℝ)+1)^2*(3*(n:ℝ)+4)) := by
        rw [hc]
        ring
      _ ≤ (Nat.centralBinom n:ℝ)^2 * (16*((n:ℝ)+1)^2*(3*(n:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = 16*((n:ℝ)+1)^2 * ((Nat.centralBinom n:ℝ)^2 * (3*(n:ℝ)+1)) := by ring
      _ ≤ 16*((n:ℝ)+1)^2 * (16:ℝ)^n := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  have hp : (0:ℝ) < 3*(n:ℝ)+1 := by positivity
  rw [one_mul]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hp.le,
    show ((4:ℝ)^n)^2 = (16:ℝ)^n by rw [← pow_mul,Nat.mul_comm n 2,pow_mul]; norm_num]
  exact centralSquare n

end SharpBounds

#print axioms SharpBounds.target_bound
