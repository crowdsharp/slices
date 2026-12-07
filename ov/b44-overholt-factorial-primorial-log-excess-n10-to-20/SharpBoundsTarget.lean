import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Overholt Brocard–abc Log-Radical Margin min_{10≤n≤20} ((1/2) log(n!) − log(∏_{p≤n} p)) ≥ C (`min_{10 <= n <= 20} ((1/2) * log(n!) - sum_{p <= n prime} log p) >= C  (1/2 -> sharp 0.9661298...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 10 20, C ≤ (1 / 2 : ℝ) * Real.log ((Nat.factorial n : ℕ) : ℝ) - (((Finset.Icc 2 n).filter Nat.Prime).sum (fun p => Real.log (p : ℝ)))

end SharpBounds
namespace SharpBounds
private def primesProd (n : ℕ) := ∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p
private theorem exp_cap : Real.exp (2*(966129/1000000 : ℝ)) ≤ 690509/100000 := by
  let t : ℝ := 67742/1000000
  have he : Real.exp (2*(966129/1000000 : ℝ))*Real.exp t = Real.exp 1 ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]
    congr 1 <;> norm_num [t]
  have h := Real.sum_le_exp_of_nonneg (x:=t) (by norm_num [t]) 5
  norm_num [Finset.sum_range_succ,Nat.factorial,t] at h
  have h1 := Real.exp_one_lt_d9
  have hs : Real.exp 1 ^ 2 ≤ (2.7182818286:ℝ)^2 := by
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1.le 2
  apply le_of_mul_le_mul_right (a := Real.exp t) _ (Real.exp_pos _)
  rw [he]
  linarith
theorem target_bound : target_pred (966129/1000000) := by
  have tab : ∀ n ∈ Finset.Icc 10 20, 690509*(primesProd n)^2 ≤ 100000*n.factorial := by decide +kernel
  intro n hn
  have hp (p : ℕ) (hh : p ∈ (Finset.Icc 2 n).filter Nat.Prime) : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.mem_filter.mp hh).2.ne_zero
  have hpr : (primesProd n : ℝ) = ∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (p:ℝ) := by simp [primesProd]
  have pos : 0 < (primesProd n : ℝ) := by
    rw [hpr]
    exact Finset.prod_pos (fun p h => lt_of_le_of_ne (Nat.cast_nonneg _) (hp p h).symm)
  have tab' : (690509:ℝ)*(primesProd n : ℝ)^2 ≤ 100000*(n.factorial : ℝ) := by exact_mod_cast tab n hn
  have num : Real.exp (2*(966129/1000000 : ℝ)) ≤ (n.factorial:ℝ)/(primesProd n : ℝ)^2 := by
    apply exp_cap.trans
    apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
    linarith
  have hl := Real.log_le_log (Real.exp_pos _) num
  rw [Real.log_exp, Real.log_div (by exact_mod_cast n.factorial_ne_zero) (pow_ne_zero _ pos.ne'), Real.log_pow] at hl
  rw [← Real.log_prod hp, ← hpr]
  push_cast at hl
  linarith
end SharpBounds
#print axioms SharpBounds.target_bound
