import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Mertens First Sum ∑_{p≤10} (ln p)/p (N = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 10), Real.log (p : ℝ) / (p : ℝ)

end SharpBounds

namespace SharpBounds
private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, t ^ (2*i+1) / (2*(i:ℝ)+1)

private theorem logLower (m j : ℕ) (t L : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2:ℝ)^j * ((1+t)/(1-t)) ≤ (m:ℝ))
    (hnum : L ≤ j * (0.6931471803:ℝ) + 2*expansion t) :
    L ≤ Real.log (m:ℝ) := by
  have hL := Real.sum_range_le_log_div h0 h1 10
  push_cast at hL
  have jL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have ht : 0 < (1+t)/(1-t) := div_pos (by linarith) (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^j * ((1+t)/(1-t))) hfac
  rw [Real.log_mul (by positivity) ht.ne', Real.log_pow] at hlog
  unfold expansion at hnum
  linarith only [hL,jL,hnum,hlog]


private theorem term2 : (3465735901/10000000000 : ℝ) ≤ Real.log (2 : ℝ) / 2 := by
  have h : (6931471803/10000000000 : ℝ) ≤ Real.log (2 : ℝ) := by
    apply logLower 2 1 (0/1 : ℝ) (6931471803/10000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (3465735901/10000000000 : ℝ) ≤ (6931471803/10000000000 : ℝ) / 2).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term3 : (3662040961/10000000000 : ℝ) ≤ Real.log (3 : ℝ) / 3 := by
  have h : (2746530721/2500000000 : ℝ) ≤ Real.log (3 : ℝ) := by
    apply logLower 3 1 (1/5 : ℝ) (2746530721/2500000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (3662040961/10000000000 : ℝ) ≤ (2746530721/2500000000 : ℝ) / 3).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term5 : (3218875823/10000000000 : ℝ) ≤ Real.log (5 : ℝ) / 5 := by
  have h : (16094379119/10000000000 : ℝ) ≤ Real.log (5 : ℝ) := by
    apply logLower 5 2 (1/9 : ℝ) (16094379119/10000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (3218875823/10000000000 : ℝ) ≤ (16094379119/10000000000 : ℝ) / 5).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term7 : (69496791/250000000 : ℝ) ≤ Real.log (7 : ℝ) / 7 := by
  have h : (3891820297/2000000000 : ℝ) ≤ Real.log (7 : ℝ) := by
    apply logLower 7 2 (3/11 : ℝ) (3891820297/2000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (69496791/250000000 : ℝ) ≤ (3891820297/2000000000 : ℝ) / 7).trans
    (div_le_div_of_nonneg_right h (by norm_num))

theorem target_bound : target_pred (525060973/400000000 : ℝ) := by
  unfold target_pred
  have checkedPrimes : (Finset.Icc (1 : ℕ) 10).filter Nat.Prime =
      {2, 3, 5, 7} := by decide +kernel
  rw [checkedPrimes]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  linarith only [term2, term3, term5, term7]

end SharpBounds

#print axioms SharpBounds.target_bound
