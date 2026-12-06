import JacobsthalFormal.ZetaContinuationBoundsV224

/-! Möbius inverse centre bound: omit the zero coefficient at four and
bound the tail starting at five by a telescoping reciprocal series. -/
set_option autoImplicit false
namespace JacobsthalFormal.V5Transfer
open scoped BigOperators
noncomputable section

private theorem inverse_square_step {x : ℝ} (hx : 0 < x) :
    1/(x+1)^2 ≤ 1/x-1/(x+1) := by
  have he : 1/x-1/(x+1) = 1/(x*(x+1)) := by field_simp <;> ring
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private theorem reciprocal_square_tail_five :
    (∑' n : ℕ, 1/((n:ℝ)+5)^2) ≤ 1/4 := by
  have hfinite (N : ℕ) :
      (∑ n ∈ Finset.range N, 1/((n:ℝ)+5)^2) ≤ 1/4-1/((N:ℝ)+4) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hs := inverse_square_step (x := (N:ℝ)+4) (by positivity)
      norm_num only [Nat.cast_add,Nat.cast_one] at *
      convert add_le_add ih hs using 1 <;> ring
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  intro N
  apply (hfinite N).trans
  have h : 0 ≤ 1/((N:ℝ)+4) := by positivity
  linarith

/-- Absolute-series bound using the vanishing fourth Möbius coefficient. -/
theorem moebius_LSeries_norm_le_29_div_18 {s : ℂ} (hs : s.re = 2) :
    ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ 29/18 := by
  let μ : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hm (n : ℕ) : ‖μ n‖ ≤ 1 := by
    change ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hsum : LSeriesSummable μ s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hm n) (by rw [hs]; norm_num)
  have hterm (n : ℕ) : ‖LSeries.term μ s n‖ ≤ 1/(n:ℝ)^2 := by
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · subst n; simp
    · rw [if_neg hn,hs,Real.rpow_two]
      exact div_le_div_of_nonneg_right (hm n) (sq_nonneg _)
  have h4 : ArithmeticFunction.moebius 4 = 0 := by
    have h := ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 2) (by decide : (2:ℕ) ≠ 0)
    norm_num at h
    exact h
  have hzero : ‖LSeries.term μ s 0‖ = 0 := by simp [LSeries.term]
  have hfour : ‖LSeries.term μ s 4‖ = 0 := by simp [LSeries.term,μ,h4]
  have hprefix : (∑ n ∈ Finset.range 5, ‖LSeries.term μ s n‖) ≤ 49/36 := by
    calc
      _ ≤ (1/(1:ℝ)^2+1/(2:ℝ)^2)+1/(3:ℝ)^2 := by
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,hzero,hfour,zero_add,add_zero]
        simpa only [Nat.cast_one,Nat.cast_ofNat] using add_le_add (add_le_add (hterm 1) (hterm 2)) (hterm 3)
      _ = 49/36 := by norm_num
  have htail : (∑' n : ℕ, ‖LSeries.term μ s (n+5)‖) ≤ 1/4 := by
    have hsq : Summable (fun n : ℕ => 1/((n:ℝ)+5)^2) := by
      have h := (summable_nat_add_iff 5).2 (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))
      simpa only [Nat.cast_add,Nat.cast_ofNat] using h
    exact (((summable_nat_add_iff 5).2 hsum.norm).tsum_le_tsum
      (fun n => by simpa only [Nat.cast_add,Nat.cast_ofNat] using hterm (n+5)) hsq).trans reciprocal_square_tail_five
  have he := hsum.norm.sum_add_tsum_nat_add 5
  have hn := norm_tsum_le_tsum_norm hsum.norm
  change ‖LSeries μ s‖ ≤ 29/18
  change ‖∑' n, LSeries.term μ s n‖ ≤ _
  linarith

/-- Unconditional Möbius lower bound on Re(s)=2. -/
theorem zeta_norm_lower_two_moebius {s : ℂ} (hs : s.re = 2) :
    (18/29:ℝ) ≤ ‖riemannZeta s‖ := by
  let μ : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hmul : riemannZeta s * LSeries μ s = 1 := by
    rw [← LSeries_one_eq_riemannZeta (by rw [hs]; norm_num)]
    exact LSeries_one_mul_Lseries_moebius (by rw [hs]; norm_num)
  have hb := moebius_LSeries_norm_le_29_div_18 hs
  have hnorm : 1 = ‖riemannZeta s‖ * ‖LSeries μ s‖ := by
    simpa only [norm_mul,norm_one] using (congrArg norm hmul).symm
  have h := mul_le_mul_of_nonneg_left hb (norm_nonneg (riemannZeta s))
  change ‖riemannZeta s‖ * ‖LSeries μ s‖ ≤ _ at h
  rw [← hnorm] at h
  linarith

/-- Height-dependent lower bound for the pole-removed centre. -/
theorem zetaPoleRemoved_center_lower_two_moebius (t : ℝ) :
    (18/29:ℝ)*Real.sqrt (1+t^2) ≤ ‖zetaPoleRemoved ((2:ℂ)+Complex.I*t)‖ := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hre : c.re = 2 := by simp [c]
  have hne : c ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hre] at this
  have hc : ‖c-1‖ = Real.sqrt (1+t^2) := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq,c,pow_two]
  change _ ≤ ‖zetaPoleRemoved c‖
  rw [zetaPoleRemoved,Function.update_of_ne hne,norm_mul,hc]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (zeta_norm_lower_two_moebius hre)
    (Real.sqrt_nonneg (1+t^2))

end
end JacobsthalFormal.V5Transfer
