import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace TwinBrunSieve.Certificate44

open Set

/-- The sine and cosine derivatives at zero, represented by exact integers. -/
def trigCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigCoeff n).2, -(trigCoeff n).1)

theorem iterated_sin_succ (n : ℕ) :
    iteratedDeriv (n+1) Real.sin = iteratedDeriv n Real.cos := by
  rw [iteratedDeriv_succ', Real.deriv_sin]

theorem iterated_cos_succ (n : ℕ) (x : ℝ) :
    iteratedDeriv (n+1) Real.cos x = -iteratedDeriv n Real.sin x := by
  rw [iteratedDeriv_succ', Real.deriv_cos']
  exact iteratedDeriv_neg n Real.sin x

theorem trig_derivatives_at_zero (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigCoeff]
  | succ n ih =>
    simp only [iterated_sin_succ, iterated_cos_succ, trigCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

/-- Every derivative of sine or cosine is bounded by one. -/
theorem trig_derivatives_abs_le_one (n : ℕ) (x : ℝ) :
    |iteratedDeriv n Real.sin x| ≤ 1 ∧ |iteratedDeriv n Real.cos x| ≤ 1 := by
  induction n with
  | zero => simpa using And.intro (Real.abs_sin_le_one x) (Real.abs_cos_le_one x)
  | succ n ih =>
    simpa only [iterated_sin_succ, iterated_cos_succ, abs_neg] using And.intro ih.2 ih.1

/-- Smooth global derivatives agree with derivatives on an interval, including its endpoints. -/
theorem iterated_within_eq {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (n : ℕ)
    (hf : ContDiff ℝ n f) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    iteratedDerivWithin n f s x = iteratedDeriv n f x := by
  unfold iteratedDerivWithin iteratedDeriv
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs hf.contDiffAt hx]

/-- The Lagrange remainder has the sharp factorial denominator. -/
theorem taylor_abs_remainder {f : ℝ → ℝ} (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hf : ContDiff ℝ (n+1) f)
    (hb : ∀ y ∈ Icc 0 x, |iteratedDeriv (n+1) f y| ≤ 1) :
    |f x - taylorWithinEval f n (Icc 0 x) 0 x| ≤ x^(n+1)/(n+1).factorial := by
  have hu := uniqueDiffOn_Icc hx
  have hd := hf.contDiffOn.differentiableOn_iteratedDerivWithin
    (m := n) (by exact_mod_cast Nat.lt_succ_self n) hu
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange hx hf.of_succ.contDiffOn
    (hd.mono Ioo_subset_Icc_self)
  rw [he, iterated_within_eq (n+1) hf hu (Ioo_subset_Icc_self hy), sub_zero,
    abs_div, abs_mul, abs_pow, abs_of_pos hx, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (by simpa using (mul_le_mul_of_nonneg_right (hb y (Ioo_subset_Icc_self hy))
        (pow_nonneg hx.le (n+1)))) (Nat.cast_nonneg _)

/-- Taylor polynomials with integer derivative coefficients. -/
noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), ((trigCoeff k).1 : ℝ) * x^k / k.factorial

noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), ((trigCoeff k).2 : ℝ) * x^k / k.factorial

theorem sin_taylor_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    taylorWithinEval Real.sin n (Icc 0 x) 0 x = sinTaylor n x := by
  rw [taylor_within_apply, sinTaylor]
  apply Finset.sum_congr rfl
  intro k _
  rw [iterated_within_eq k Real.contDiff_sin (uniqueDiffOn_Icc hx) ⟨le_rfl,hx.le⟩,
    (trig_derivatives_at_zero k).1]
  simp only [sub_zero, smul_eq_mul]
  ring

theorem cos_taylor_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    taylorWithinEval Real.cos n (Icc 0 x) 0 x = cosTaylor n x := by
  rw [taylor_within_apply, cosTaylor]
  apply Finset.sum_congr rfl
  intro k _
  rw [iterated_within_eq k Real.contDiff_cos (uniqueDiffOn_Icc hx) ⟨le_rfl,hx.le⟩,
    (trig_derivatives_at_zero k).2]
  simp only [sub_zero, smul_eq_mul]
  ring

theorem sin_taylor_error (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |Real.sin x - sinTaylor n x| ≤ x^(n+1)/(n+1).factorial := by
  rw [← sin_taylor_eq n hx]
  exact taylor_abs_remainder n hx Real.contDiff_sin
    (fun y _ => (trig_derivatives_abs_le_one (n+1) y).1)

theorem cos_taylor_error (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |Real.cos x - cosTaylor n x| ≤ x^(n+1)/(n+1).factorial := by
  rw [← cos_taylor_eq n hx]
  exact taylor_abs_remainder n hx Real.contDiff_cos
    (fun y _ => (trig_derivatives_abs_le_one (n+1) y).2)

/-- The exact finite formulas used by the candidate generator at terms = 15. -/
noncomputable def sinPoly15 (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 15, (-1 : ℝ)^k * x^(2*k+1) / (2*k+1).factorial

noncomputable def cosPoly15 (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 16, (-1 : ℝ)^k * x^(2*k) / (2*k).factorial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sin_taylor30_eq (x : ℝ) : sinTaylor 30 x = sinPoly15 x := by
  norm_num [sinTaylor, sinPoly15, Finset.sum_range_succ, trigCoeff, Nat.factorial]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cos_taylor31_eq (x : ℝ) : cosTaylor 31 x = cosPoly15 x := by
  norm_num [cosTaylor, cosPoly15, Finset.sum_range_succ, trigCoeff, Nat.factorial]

theorem sin_poly15_error {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin x - sinPoly15 x| ≤ x^31 / (31 : ℕ).factorial := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    norm_num [sinPoly15, Finset.sum_range_succ]
  · simpa only [sin_taylor30_eq] using sin_taylor_error 30 h

theorem cos_poly15_error {x : ℝ} (hx : 0 ≤ x) :
    |Real.cos x - cosPoly15 x| ≤ x^32 / (32 : ℕ).factorial := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    norm_num [cosPoly15, Finset.sum_range_succ]
  · simpa only [cos_taylor31_eq] using cos_taylor_error 31 h

end TwinBrunSieve.Certificate44
