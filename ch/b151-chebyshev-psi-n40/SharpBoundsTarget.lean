import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpBounds

/-- Chebyshev Second Function ψ(40) Lower Bound (N = 40). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ n ∈ Finset.Icc 1 40, ArithmeticFunction.vonMangoldt n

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


private theorem lcm10 : Nat.lcmUpto 10 = 2520 := by
  rw [lcmStep (9 : ℕ), lcmStep (8 : ℕ), lcmStep (7 : ℕ), lcmStep (6 : ℕ), lcmStep (5 : ℕ), lcmStep (4 : ℕ), lcmStep (3 : ℕ), lcmStep (2 : ℕ), lcmStep (1 : ℕ), lcmStep (0 : ℕ), lcm0] <;> decide +kernel

private theorem lcm20 : Nat.lcmUpto 20 = 232792560 := by
  rw [lcmStep (19 : ℕ), lcmStep (18 : ℕ), lcmStep (17 : ℕ), lcmStep (16 : ℕ), lcmStep (15 : ℕ), lcmStep (14 : ℕ), lcmStep (13 : ℕ), lcmStep (12 : ℕ), lcmStep (11 : ℕ), lcmStep (10 : ℕ), lcm10] <;> decide +kernel

private theorem lcm30 : Nat.lcmUpto 30 = 2329089562800 := by
  rw [lcmStep (29 : ℕ), lcmStep (28 : ℕ), lcmStep (27 : ℕ), lcmStep (26 : ℕ), lcmStep (25 : ℕ), lcmStep (24 : ℕ), lcmStep (23 : ℕ), lcmStep (22 : ℕ), lcmStep (21 : ℕ), lcmStep (20 : ℕ), lcm20] <;> decide +kernel

private theorem lcm40 : Nat.lcmUpto 40 = 5342931457063200 := by
  rw [lcmStep (39 : ℕ), lcmStep (38 : ℕ), lcmStep (37 : ℕ), lcmStep (36 : ℕ), lcmStep (35 : ℕ), lcmStep (34 : ℕ), lcmStep (33 : ℕ), lcmStep (32 : ℕ), lcmStep (31 : ℕ), lcmStep (30 : ℕ), lcm30] <;> decide +kernel

private theorem checkedLower :
    (905363771/25000000 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 40, ArithmeticFunction.vonMangoldt n := by
  rw [psiAsLog, lcm40]
  apply logLower 5342931457063200 52 (42620686539/500000000000 : ℝ) (905363771/25000000 : ℝ)
  all_goals norm_num [expansion,Finset.sum_range_succ]

theorem target_bound : target_pred (905363771/25000000 : ℝ) := checkedLower

end SharpBounds

#print axioms SharpBounds.target_bound
