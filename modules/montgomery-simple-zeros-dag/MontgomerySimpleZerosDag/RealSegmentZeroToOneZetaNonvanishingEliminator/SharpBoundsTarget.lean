import MontgomerySimpleZerosDag.Specs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open Complex Filter Set
open scoped Topology

namespace MontgomerySimpleZerosDag.RealSegmentZeroToOneZetaNonvanishingEliminator

private noncomputable def term (n : ℕ) (s : ℂ) : ℂ :=
  ((n : ℂ) + 1) ^ (-s)

private noncomputable def etaTerm (n : ℕ) (s : ℂ) : ℂ :=
  term (2 * n) s - term (2 * n + 1) s

private noncomputable def eta (s : ℂ) : ℂ := ∑' n : ℕ, etaTerm n s

private theorem etaTerm_bound (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖etaTerm n s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  let a : ℝ := 2 * n + 1
  let b : ℝ := 2 * n + 2
  let f (x : ℝ) := (x : ℂ) ^ (-s)
  let d (x : ℝ) := (-s) * (x : ℂ) ^ (-s - 1)
  have hle : a ≤ b := by dsimp [a, b]; linarith
  have hdiff : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by dsimp [a]; positivity) hx.1
    have hn : s ≠ 0 := fun he => by rw [he, zero_re] at hs; exact lt_irrefl _ hs
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' (neg_ne_zero.mpr hn)).hasDerivWithinAt
  have hbound (x : ℝ) (hx : x ∈ Icc a b) :
      ‖d x‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
    have hx1 : (n : ℝ) + 1 ≤ x := by
      have hn : (0 : ℝ) ≤ n := by positivity
      have hax := hx.1
      dsimp [a] at hax
      linarith
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    dsimp only [d]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_nonneg hx0.le]
    · simp only [sub_re, neg_re, one_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx1 (by linarith)) (norm_nonneg _)
    · simp only [sub_re, neg_re, one_re]
      linarith
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  have hb : b - a = 1 := by dsimp [a, b]; ring
  rw [hb, norm_one, mul_one, norm_sub_rev] at h
  convert h using 1
  unfold etaTerm term f a b
  push_cast
  ring_nf

private theorem etaTerm_summable_of_re_pos (s : ℂ) (hs : 0 < s.re) :
    Summable (fun n => etaTerm n s) := by
  have hh : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s.re - 1)) := by
    exact_mod_cast (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -s.re - 1 < -1))
  exact (hh.mul_left ‖s‖).of_norm_bounded fun n => etaTerm_bound n s hs

private theorem eta_differentiableOn : DifferentiableOn ℂ eta {s : ℂ | 0 < s.re} := by
  intro z hz
  change 0 < z.re at hz
  let a : ℝ := z.re / 2
  let R : ℝ := ‖z‖ + 1
  let U : Set ℂ := {s | a < s.re} ∩ {s | ‖s‖ < R}
  have ha : 0 < a := half_pos hz
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨half_lt_self hz, (show ‖z‖ < ‖z‖ + 1 from lt_add_one _)⟩
  have hm : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-a - 1)) := by
    exact_mod_cast (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -a - 1 < -1))
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun s => term n s) U := by
    intro s _
    exact ((hasDerivAt_neg' s).const_cpow (Or.inl (show (n : ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero))).differentiableAt.differentiableWithinAt
  have etaU : DifferentiableOn ℂ eta U := by
    apply Complex.differentiableOn_tsum_of_summable_norm (hm.mul_left R)
      (fun n => (hdiff (2*n)).sub (hdiff (2*n+1))) hU
    intro n s hs
    have hsa : a < s.re := hs.1
    have hsR : ‖s‖ < R := hs.2
    refine (etaTerm_bound n s (ha.trans hsa)).trans ?_
    exact mul_le_mul hsR.le
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by linarith : -s.re - 1 ≤ -a - 1))
      (Real.rpow_nonneg (by positivity) _) (norm_nonneg _ |>.trans hsR.le)
  exact (etaU.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

private theorem eta_zeta_right (s : ℂ) (hs : 1 < s.re) :
    eta s = (1 - (2 : ℂ) ^ (1-s)) * riemannZeta s := by
  let r (n : ℕ) := term n s
  have hr : Summable r := by
    have hh := (summable_riemannZetaSummand hs).of_norm
    have hh' := (summable_nat_add_iff (f := riemannZetaSummandHom
      (ne_zero_of_one_lt_re hs)) 1).mpr hh
    simpa [r, term, riemannZetaSummandHom, Nat.cast_add] using hh'
  have hz : (∑' n, r n) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp_rw [r, term, cpow_neg, one_div]
  have hE : Summable (fun n => r (2*n)) := hr.comp_injective (fun m n h => by omega)
  have hO : Summable (fun n => r (2*n+1)) := hr.comp_injective (fun m n h => by omega)
  have hord (n : ℕ) : r (2*n+1) = (2 : ℂ)^(-s) * r n := by
    simp only [r, term, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : ℂ) * n + 1 + 1 = (2 : ℂ) * (n+1) by ring]
    have h := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := (n : ℝ)+1) (by norm_num) (by positivity) (-s)
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_one,
      Complex.ofReal_natCast] using h
  have hsum := tsum_even_add_odd (f := r) hE hO
  have hv : (∑' n, r (2*n+1)) = (2 : ℂ)^(-s) * riemannZeta s := by
    simp_rw [hord, tsum_mul_left, hz]
  rw [hz, hv] at hsum
  change (∑' n, (r (2*n) - r (2*n+1))) = _
  rw [hE.tsum_sub hO, hv]
  have hpow : (2 : ℂ) ^ (1-s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  rw [hpow]
  linear_combination hsum

private theorem eta_zeta (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    eta s = (1 - (2 : ℂ) ^ (1-s)) * riemannZeta s := by
  let U : Set ℂ := {s | 0 < s.re}
  let F (s : ℂ) := (s-1) * eta s
  let G (s : ℂ) := (1 - (2 : ℂ) ^ (1-s)) * riemannZeta₁ s
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hF : AnalyticOnNhd ℂ F U :=
    (differentiableOn_id.sub_const _ |>.mul eta_differentiableOn).analyticOnNhd ho
  have hD : Differentiable ℂ (fun s : ℂ => (2 : ℂ) ^ (1-s)) := by
    intro z
    exact ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z) |>.const_cpow
      (Or.inl (by norm_num))).differentiableAt
  have hG : AnalyticOnNhd ℂ G U :=
    (((differentiable_const (c := (1 : ℂ))).sub hD).mul differentiable_riemannZeta₁).differentiableOn.analyticOnNhd ho
  have hre (z : ℂ) (hz : 1 < z.re) : F z = G z := by
    have hne : z ≠ 1 := fun h => by simp [h] at hz
    unfold F G
    rw [eta_zeta_right _ hz, riemannZeta_eq_inv_sub_mul hne]
    have hcancel : (z - 1) * (z - 1)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination (1 - (2 : ℂ) ^ (1-z)) * riemannZeta₁ z * hcancel
  have hEqR : EqOn F G {z : ℂ | 1 < z.re} := fun z hz => hre z hz
  have hoR : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have h2R : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2 : ℂ) ∈ U by norm_num [U])
    (eventuallyEq_of_mem (hoR.mem_nhds h2R) hEqR)
  have h := heq (show s ∈ U from hs)
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  unfold F G at h
  rw [riemannZeta_eq_inv_sub_mul hs1]
  apply mul_left_cancel₀ hne
  rw [h]
  field_simp

theorem real_01_zeta_nonvanish_ok : Specs.RealSegmentZeroToOneZetaNonvanishingEliminatorSpec := by
  intro x hx hx1 hz
  have hs : 0 < (x : ℂ).re := hx
  have hne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have he := eta_zeta (x : ℂ) hs hne
  rw [hz, mul_zero] at he
  let f (n : ℕ) : ℝ := (2*n+1 : ℝ)^(-x) - (2*n+2 : ℝ)^(-x)
  have hterm (n : ℕ) : etaTerm n (x : ℂ) = (f n : ℂ) := by
    simp only [etaTerm, term, f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_sub, Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2*n+1),
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2*n+2), Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring_nf
  have hf : Summable f := by
    have H := (etaTerm_summable_of_re_pos (x : ℂ) hx).congr hterm
    exact Complex.reCLM.summable H
  have hpos (n : ℕ) : 0 < f n := by
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith))
  have htotal : 0 < ∑' n, f n := (hpos 0).trans_le (hf.le_tsum 0 fun n _ => (hpos n).le)
  have hfzero : (∑' n, f n) = 0 := by
    have h : (↑(∑' n, f n) : ℂ) = eta (x : ℂ) := by
      rw [Complex.ofReal_tsum, eta]
      exact tsum_congr fun n => (hterm n).symm
    exact Complex.ofReal_inj.mp (h.trans he)
  exact (ne_of_gt htotal) hfzero

end MontgomerySimpleZerosDag.RealSegmentZeroToOneZetaNonvanishingEliminator
