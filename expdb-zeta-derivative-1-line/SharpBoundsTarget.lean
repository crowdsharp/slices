import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.Harmonic.Bounds
import JacobsthalFormal.ZetaEulerContinuationV224
/- SharpBounds Locked Spec: expdb-zeta-derivative-1-line
   Explicit 1-Line Derivative Bound |zeta'(1 + it)| <= C * (log t)^2
   Formula: |zeta'(1 + it)| <= C * (log t)^2  (all t >= 3)
   Domain:  Trudgian / Patel explicit 1-line derivative bound -/
import Mathlib.Tactic

namespace SharpBounds

/-- Canonical target predicate for `expdb-zeta-derivative-1-line` (audit & refine Mathlib signature before unlocking). -/
def ExpdbZetaDerivative1LineBoundAt (C actual : ℝ) : Prop :=
  actual ≤ C

end SharpBounds

namespace SharpBounds

open Filter JacobsthalFormal
open scoped BigOperators

noncomputable def zetaOnePoint (t : ℝ) : ℂ := 1 + Complex.I * t

theorem log_height_at_least_one {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have he : Real.exp 1 ≤ t := Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans ht)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he

private theorem shifted_rpow_sum_le_five : (∑' k : ℕ, (k + 1 : ℝ) ^ (-(5 / 4 : ℝ))) ≤ 5 := by
  have h : (∑' k : ℕ, (k + 1 : ℝ) ^ (-(5 / 4 : ℝ))) = mertensDirichletZeta (5 / 4) := by
    rw [mertensDirichletZeta_shift (by norm_num : (1 : ℝ) < 5 / 4)]
    apply tsum_congr
    intro k
    rw [Real.rpow_neg (by positivity), one_div]
  rw [h]
  exact (zeta_real_series_upper (by norm_num : (1 : ℝ) < 5 / 4)).trans (by norm_num)

private theorem shifted_rpow_summable : Summable (fun k : ℕ => (k + 1 : ℝ) ^ (-(5 / 4 : ℝ))) := by
  have h : Summable (fun k : ℕ => (k : ℝ) ^ (-(5 / 4 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private theorem zeta_truncation_identity (N : ℕ) {s : ℂ} (hs : 0 < s.re) (h₁ : s ≠ 1) :
    (s - 1) * (riemannZeta s - ∑ n ∈ Finset.range N, (n + 1 : ℂ) ^ (-s)) =
      (N + 1 : ℂ) ^ (1 - s) + ∑' k : ℕ, zetaEulerCell (k + N) s := by
  have hp := zetaEulerRegularized_eq_poleRemoved hs
  rw [zetaEulerRegularized, zetaPoleRemoved, Function.update_of_ne h₁] at hp
  rw [← (zetaEulerCell_summable hs).sum_add_tsum_nat_add N, ← add_assoc,
    zetaEulerCell_partial_sum N s] at hp
  linear_combination -hp

set_option maxHeartbeats 3500000 in
theorem zeta_log_bound_near_one {t : ℝ} {s : ℂ} (ht : 3 ≤ t)
    (hre : 1 - 1 / (4 * Real.log t) ≤ s.re) (hsize : ‖s‖ ≤ 2 * t)
    (hpole : 1 ≤ ‖s - 1‖) : ‖riemannZeta s‖ ≤ 25 * Real.log t := by
  let L := Real.log t
  have ht0 : 0 < t := by linarith
  have hL1 : 1 ≤ L := log_height_at_least_one ht
  have hL : 0 < L := by linarith
  have hR : 1 / (4 * L) ≤ 1 / 4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  have hs3 : (3 / 4 : ℝ) ≤ s.re := by linarith only [hre, hR]
  have hs : 0 < s.re := by linarith
  have hd : 0 < ‖s - 1‖ := by linarith
  have hne : s ≠ 1 := by
    intro h
    have hz : ‖s - 1‖ = 0 := by rw [h, sub_self, norm_zero]
    linarith only [hpole, hz]
  let N : ℕ := ⌊t ^ 2⌋₊ + 1
  have hN : t ^ 2 ≤ (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (t ^ 2)).le
  have hNu : (N : ℝ) + 1 ≤ t ^ 3 := by
    have hf := Nat.floor_le (sq_nonneg t)
    have hmul := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
    have h9 : (9 : ℝ) ≤ t ^ 2 := by nlinarith only [sq_nonneg (t - 3), ht]
    dsimp [N]
    push_cast
    nlinarith only [hf, hmul, h9]
  have hN0 : 0 < (N : ℝ) := (sq_pos_of_pos ht0).trans_le hN
  have hNa : 1 ≤ (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N by dsimp [N]; omega)
  have log_bound {a : ℝ} (ha : 0 < a) (hua : a ≤ (N : ℝ) + 1) : Real.log a ≤ 3 * L := by
    have h := Real.log_le_log ha (hua.trans hNu)
    rw [Real.log_pow] at h
    exact h
  have rpow_bound {a : ℝ} (ha : 1 ≤ a) (hua : a ≤ (N : ℝ) + 1) : a ^ (1 - s.re) ≤ 3 := by
    have ha0 : 0 < a := by linarith
    have hal := Real.log_nonneg ha
    have hq : 0 ≤ 1 / (4 * L) := by positivity
    have hx := mul_le_mul_of_nonneg_right
      (show 1 - s.re ≤ 1 / (4 * L) by linarith only [hre]) hal
    have hy := mul_le_mul_of_nonneg_left (log_bound ha0 hua) hq
    have hid : 1 / (4 * L) * (3 * L) = (3 / 4 : ℝ) := by field_simp <;> ring
    rw [hid] at hy
    rw [Real.rpow_def_of_pos ha0]
    exact (Real.exp_le_exp.mpr (by linarith only [hx, hy] : Real.log a * (1 - s.re) ≤ 1)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  let P := ∑ n ∈ Finset.range N, (n + 1 : ℂ) ^ (-s)
  have hp : ‖P‖ ≤ 3 * (1 + 3 * L) := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ n ∈ Finset.range N, ‖(n + 1 : ℂ) ^ (-s)‖ ≤ 3 * (1 / (n + 1 : ℝ)) := by
      intro n hn
      have hna : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [show (0 : ℝ) ≤ n by positivity]
      have hnR : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        exact_mod_cast (show n + 1 ≤ N + 1 from Nat.succ_le_succ (Finset.mem_range.mp hn).le)
      have hnp : 0 < (n : ℝ) + 1 := by positivity
      have hc := Complex.norm_cpow_eq_rpow_re_of_pos hnp (-s)
      simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.neg_re] at hc
      rw [hc, show -s.re = (1 - s.re) + (-1) by ring,
        Real.rpow_add hnp, Real.rpow_neg_one]
      simpa only [one_div] using mul_le_mul_of_nonneg_right (rpow_bound hna hnR)
        (show 0 ≤ ((n : ℝ) + 1)⁻¹ by positivity)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    have hh : (∑ n ∈ Finset.range N, 1 / (n + 1 : ℝ)) = (harmonic N : ℝ) := by
      simp [harmonic, one_div]
    rw [hh]
    exact mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log N).trans
      (add_le_add le_rfl (log_bound hN0 (by linarith)))) (by norm_num)
  let K := ‖s - 1‖ * ‖s‖ / t
  have term_bound (k : ℕ) : ‖zetaEulerCell (k + N) s‖ ≤ K * (k + 1 : ℝ) ^ (-(5 / 4 : ℝ)) := by
    let a := (k : ℝ) + N + 1
    have ha1 : (1 : ℝ) ≤ a := by
      dsimp [a]
      linarith only [show (0 : ℝ) ≤ k by positivity, hN0]
    have ha : 0 < a := by linarith
    have hta : t ^ 2 ≤ a := by dsimp [a]; linarith only [hN, show (0 : ℝ) ≤ k by positivity]
    have hka : (k : ℝ) + 1 ≤ a := by dsimp [a]; linarith only [hN0]
    have hroot : a ^ (-(1 / 2 : ℝ)) ≤ 1 / t := by
      calc
        _ ≤ (t ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by positivity) hta (by norm_num)
        _ = _ := by
          rw [← Real.rpow_natCast_mul ht0.le 2 (-(1 / 2 : ℝ))]
          norm_num [Real.rpow_neg_one, one_div]
    have hexp : a ^ (-(5 / 4 : ℝ)) ≤ (k + 1 : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hka (by norm_num)
    calc
      _ ≤ ‖s - 1‖ * ‖s‖ * a ^ (-s.re - 1) := by
        simpa only [a, Nat.cast_add] using zetaEulerCell_norm_bound hs (k + N)
      _ ≤ ‖s - 1‖ * ‖s‖ * a ^ (-(7 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) (by positivity)
      _ = ‖s - 1‖ * ‖s‖ * (a ^ (-(1 / 2 : ℝ)) * a ^ (-(5 / 4 : ℝ))) := by
        rw [← Real.rpow_add ha]; norm_num
      _ ≤ ‖s - 1‖ * ‖s‖ * ((1 / t) * (k + 1 : ℝ) ^ (-(5 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hroot hexp (by positivity) (by positivity)) (by positivity)
      _ = K * (k + 1 : ℝ) ^ (-(5 / 4 : ℝ)) := by dsimp [K]; ring
  have htail : ‖∑' k, zetaEulerCell (k + N) s‖ ≤ 10 * ‖s - 1‖ := by
    have hs₁ := (summable_nat_add_iff N).mpr (zetaEulerCell_summable hs)
    have hs₂ := shifted_rpow_summable
    have hq : ‖s‖ / t ≤ 2 := (div_le_iff₀ ht0).mpr (by linarith only [hsize])
    calc
      _ ≤ ∑' k, ‖zetaEulerCell (k + N) s‖ := norm_tsum_le_tsum_norm hs₁.norm
      _ ≤ ∑' k : ℕ, K * (k + 1 : ℝ) ^ (-(5 / 4 : ℝ)) := hs₁.norm.tsum_le_tsum term_bound (hs₂.mul_left K)
      _ ≤ K * 5 := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left shifted_rpow_sum_le_five (by dsimp [K]; positivity)
      _ ≤ 10 * ‖s - 1‖ := by
        dsimp [K]
        rw [mul_div_assoc]
        nlinarith only [mul_le_mul_of_nonneg_left hq (norm_nonneg (s - 1))]
  have hpower : ‖(N + 1 : ℂ) ^ (1 - s)‖ ≤ 3 := by
    have hc := Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < (N : ℝ) + 1 by positivity) (1 - s)
    simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.sub_re, Complex.one_re] at hc
    rw [hc]
    exact rpow_bound (by linarith only [hN0]) le_rfl
  have herr : ‖riemannZeta s - P‖ ≤ 13 := by
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [← norm_mul, show (s - 1) * (riemannZeta s - P) = _ from zeta_truncation_identity N hs hne]
    exact (norm_add_le _ _).trans (by linarith only [hpower, htail, hpole])
  have h := norm_add_le (riemannZeta s - P) P
  rw [sub_add_cancel] at h
  linarith only [h, herr, hp, hL1]

open Metric

theorem oneLine_zeta_derivative_bound {t : ℝ} (ht : 3 ≤ t) :
    ‖deriv riemannZeta (zetaOnePoint t)‖ ≤ 100 * (Real.log t) ^ 2 := by
  let L := Real.log t
  let c := zetaOnePoint t
  let r := 1 / (4 * L)
  have hL1 : 1 ≤ L := log_height_at_least_one ht
  have hL : 0 < L := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₄ : r ≤ 1 / 4 := by
    dsimp [r]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith only [hL1]
  have ht0 : 0 ≤ t := by linarith
  have hcRe : c.re = 1 := by simp [c, zetaOnePoint, Complex.mul_re]
  have hcNorm : ‖c‖ ≤ 1 + t := by
    simpa [c, zetaOnePoint, norm_mul, abs_of_nonneg ht0] using
      norm_add_le (1 : ℂ) (Complex.I * (t : ℂ))
  have hcPole : ‖c - 1‖ = t := by
    have he : c - 1 = Complex.I * (t : ℂ) := by unfold c zetaOnePoint; ring
    rw [he, norm_mul]
    simp [abs_of_nonneg ht0]
  have geometry (z : ℂ) (hz : ‖z - c‖ ≤ r) :
      1 - r ≤ z.re ∧ ‖z‖ ≤ 2 * t ∧ 1 ≤ ‖z - 1‖ := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hz)).1
    rw [Complex.sub_re, hcRe] at hre
    have hnorm := norm_add_le (z - c) c
    rw [sub_add_cancel] at hnorm
    have hz' : ‖c - z‖ ≤ r := by simpa only [norm_sub_rev] using hz
    have hpole := norm_add_le (c - z) (z - 1)
    rw [sub_add_sub_cancel, hcPole] at hpole
    exact ⟨by linarith only [hre], by linarith only [hnorm, hz, hcNorm, hr₄, ht],
      by linarith only [hpole, hz', hr₄, ht]⟩
  have hdiff : DifferentiableOn ℂ riemannZeta (closedBall c r) := by
    intro z hz
    have hdz : ‖z - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hpole := (geometry z hdz).2.2
    have hne : z ≠ 1 := by
      intro he
      have hzero : ‖z - 1‖ = 0 := by rw [he, sub_self, norm_zero]
      linarith only [hpole, hzero]
    exact (differentiableAt_riemannZeta hne).differentiableWithinAt
  have hC : ∀ z ∈ sphere c r, ‖riemannZeta z‖ ≤ 25 * L := by
    intro z hz
    have hdz : ‖z - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
    obtain ⟨hσ, hsize, hpole⟩ := geometry z hdz.le
    exact zeta_log_bound_near_one ht hσ hsize hpole
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hdiff.mono closure_ball_subset_closedBall).diffContOnCl hC
  change ‖deriv riemannZeta c‖ ≤ 100 * L ^ 2
  calc
    _ ≤ 25 * L / r := h
    _ = 100 * L ^ 2 := by dsimp [r]; field_simp <;> ring

structure ZetaDerivativeOneLineCertificate where
  coefficient : ℝ
  estimate : ∀ {t : ℝ}, 3 ≤ t → ‖deriv riemannZeta (zetaOnePoint t)‖ ≤ coefficient * (Real.log t) ^ 2

def checkedZetaDerivative : ZetaDerivativeOneLineCertificate := ⟨100, @oneLine_zeta_derivative_bound⟩

theorem derivative_bound_at : ExpdbZetaDerivative1LineBoundAt 100 checkedZetaDerivative.coefficient := by
  exact le_rfl

end SharpBounds

#print axioms SharpBounds.derivative_bound_at



namespace SharpBounds

/-- Airtight Mathlib-bound spec: explicit 1-line derivative upper bound `|ζ'(1 + i t)| ≤ C * (log t)²`
    for all `t ≥ 3`. -/
def ExpdbZetaDerivative1LineBound (C : ℝ) : Prop :=
  ∀ t : ℝ, 3 ≤ t → ‖deriv riemannZeta (1 + Complex.I * t)‖ ≤ C * (Real.log t) ^ 2

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.ExpdbZetaDerivative1LineBound 100 := by
  intro t ht
  simpa only [SharpBounds.zetaOnePoint] using SharpBounds.oneLine_zeta_derivative_bound ht

#print axioms SharpBounds.target_bound
