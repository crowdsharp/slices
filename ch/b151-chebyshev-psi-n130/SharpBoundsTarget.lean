import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpBounds

/-- Chebyshev Second Function ψ(130) Lower Bound (N = 130). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ n ∈ Finset.Icc 1 130, ArithmeticFunction.vonMangoldt n

end SharpBounds

namespace SharpBounds

private theorem lcmStep (n : ℕ) :
    Nat.lcmUpto (n+1) = Nat.lcm (n+1) (Nat.lcmUpto n) := by
  have he : insert (n+1) (Finset.Icc 1 n) = Finset.Icc 1 (n+1) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold Nat.lcmUpto
  rw [← he, Finset.lcm_insert] <;> rfl

private theorem lcm0 : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]

private theorem psiAsLog (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) =
      Real.log (Nat.lcmUpto N) := by
  have hi : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hl := Chebyshev.psi_eq_log_lcmUpto N
  simpa only [Chebyshev.psi, Nat.floor_natCast, hi] using hl
private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 3, t ^ (2*i+1) / (2*(i:ℝ)+1)

private theorem logLower (m j : ℕ) (t L : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2:ℝ)^j * ((1+t)/(1-t)) ≤ (m:ℝ))
    (hnum : L ≤ j * (0.6931471803:ℝ) + 2*expansion t) :
    L ≤ Real.log (m:ℝ) := by
  have hL := Real.sum_range_le_log_div h0 h1 3
  have jL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have ht : 0 < (1+t)/(1-t) := div_pos (by linarith) (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^j * ((1+t)/(1-t))) hfac
  rw [Real.log_mul (by positivity) ht.ne', Real.log_pow] at hlog
  unfold expansion at hnum
  linarith only [hL,jL,hnum,hlog]


/-- Compute the least common multiple of 1 through n by structural recursion. -/
private def lcmThrough : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (n + 1) (lcmThrough n)

private theorem lcmThrough_eq (n : ℕ) : lcmThrough n = Nat.lcmUpto n := by
  induction n with
  | zero => exact lcm0.symm
  | succ n ih => rw [lcmThrough, ih, lcmStep]

set_option maxRecDepth 4096 in
private theorem lcm130 : Nat.lcmUpto 130 = 13353756090997411579403749204440236542538872688049072000 :=
  (lcmThrough_eq 130).symm.trans (show lcmThrough 130 = 13353756090997411579403749204440236542538872688049072000 from rfl)

private theorem checkedLower :
    (12693139267/100000000 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 130, ArithmeticFunction.vonMangoldt n := by
  rw [psiAsLog, lcm130]
  apply logLower 13353756090997411579403749204440236542538872688049072000 183 (21351676879/500000000000 : ℝ) (12693139267/100000000 : ℝ)
  all_goals norm_num [expansion,Finset.sum_range_succ]

theorem target_bound : target_pred (12693139267/100000000 : ℝ) := checkedLower

end SharpBounds

#print axioms SharpBounds.target_bound
