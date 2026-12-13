import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpBounds

/-- Chebyshev Second Function ψ(150) Lower Bound (N = 150). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ n ∈ Finset.Icc 1 150, ArithmeticFunction.vonMangoldt n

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
  ∑ i ∈ Finset.range 10, t ^ (2*i+1) / (2*(i:ℝ)+1)

private theorem logLower (m j : ℕ) (t L : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2:ℝ)^j * ((1+t)/(1-t)) ≤ (m:ℝ))
    (hnum : L ≤ j * (0.6931471803:ℝ) + 2*expansion t) :
    L ≤ Real.log (m:ℝ) := by
  have hL := Real.sum_range_le_log_div h0 h1 10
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
private theorem lcm150 : Nat.lcmUpto 150 = 4963595372164418730243844250278933730416682962970482173955824000 :=
  (lcmThrough_eq 150).symm.trans (show lcmThrough 150 = 4963595372164418730243844250278933730416682962970482173955824000 from rfl)

private theorem checkedLower :
    (2933299823/20000000 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 150, ArithmeticFunction.vonMangoldt n := by
  rw [psiAsLog, lcm150]
  apply logLower 4963595372164418730243844250278933730416682962970482173955824000 211 (202624639399/1000000000000 : ℝ) (2933299823/20000000 : ℝ)
  all_goals norm_num [expansion,Finset.sum_range_succ]

theorem target_bound : target_pred (2933299823/20000000 : ℝ) := checkedLower

end SharpBounds

#print axioms SharpBounds.target_bound
