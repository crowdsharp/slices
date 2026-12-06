import StieltjesGamma1Analytic
import StieltjesGamma1Numerics
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpBounds
def StieltjesGamma1WidthAt (gamma1 : ℝ) (W : ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ gamma1 ∧ gamma1 ≤ b ∧ b - a ≤ W
end SharpBounds

open JacobsthalFormal JacobsthalLean
open scoped BigOperators
set_option autoImplicit false

open Set Filter MeasureTheory intervalIntegral

private noncomputable def logTerm (x : ℝ) : ℝ := Real.log x / x

private noncomputable def logTermSlope (x : ℝ) : ℝ := (1 - Real.log x) / x ^ 2

private noncomputable def logTermCurvature (x : ℝ) : ℝ := (2 * Real.log x - 3) / x ^ 3

private theorem logTerm_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logTerm (logTermSlope x) x := by
  unfold logTerm logTermSlope
  convert (Real.hasDerivAt_log hx.ne').div (hasDerivAt_id x) hx.ne' using 1
  · rfl
  · simp only [id_eq]
    field_simp [hx.ne']

private theorem logTermSlope_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logTermSlope (logTermCurvature x) x := by
  unfold logTermSlope logTermCurvature
  convert ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx.ne')).div
    ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hx.ne') using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Pi.sub_apply]
    field_simp [hx.ne'] <;> ring

private theorem logTermCurvature_nonneg {x : ℝ} (hx : 0 < x)
    (hl : (3 / 2 : ℝ) ≤ Real.log x) : 0 ≤ logTermCurvature x := by
  exact div_nonneg (by linarith only [hl]) (by positivity)

/-- On each unit interval the Euler–Maclaurin remainder is the integral of
the curvature against a quadratic kernel lying between zero and one eighth. -/
private theorem trapezoid_error {a : ℝ} (ha : 0 < a)
    (hl : (3 / 2 : ℝ) ≤ Real.log a) :
    let error := (logTerm a + logTerm (a + 1)) / 2 - ∫ x in a..a + 1, logTerm x
    0 ≤ error ∧ error ≤ (logTermSlope (a + 1) - logTermSlope a) / 8 := by
  dsimp only
  let p : ℝ → ℝ := fun x => x - a - 1 / 2
  let q : ℝ → ℝ := fun x => (x - a) * (x - (a + 1)) / 2
  have hab : a ≤ a + 1 := by linarith
  have hpos (x : ℝ) (hx : x ∈ uIcc a (a + 1)) : 0 < x :=
    ha.trans_le ((uIcc_of_le hab ▸ hx).1)
  have hp (x : ℝ) : HasDerivAt p 1 x := by
    simpa [p] using (((hasDerivAt_id x).sub_const a).sub_const (1 / 2 : ℝ))
  have hq (x : ℝ) : HasDerivAt q (p x) x := by
    convert ((((hasDerivAt_id x).sub_const a).mul
      ((hasDerivAt_id x).sub_const (a + 1))).div_const 2) using 1
    · funext t
      rfl
    · simp only [id_eq, p]
      ring
  have hp_cont : Continuous p := (continuous_id.sub continuous_const).sub continuous_const
  have hq_cont : Continuous q :=
    ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).div_const 2
  have hf' : ContinuousOn logTermSlope (uIcc a (a + 1)) :=
    fun x hx => (logTermSlope_hasDerivAt (hpos x hx)).continuousAt.continuousWithinAt
  have hf'' : ContinuousOn logTermCurvature (uIcc a (a + 1)) := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have hc : ContinuousAt logTermCurvature x := by
      unfold logTermCurvature
      have hd : ContinuousAt (fun t : ℝ => t ^ (3 : ℕ)) x := continuousAt_id.pow 3
      exact ContinuousAt.div (((Real.continuousAt_log hx0).const_mul 2).sub continuousAt_const)
        hd (pow_ne_zero 3 hx0)
    exact hc.continuousWithinAt
  have hparts₁ := integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (fun x _ => hp x) (fun x hx => logTerm_hasDerivAt (hpos x hx))
    (continuous_const.intervalIntegrable _ _) hf'.intervalIntegrable
  rw [show p a = -(1 / 2 : ℝ) by dsimp [p]; ring,
    show p (a + 1) = (1 / 2 : ℝ) by dsimp [p]; ring] at hparts₁
  simp only [one_mul] at hparts₁
  have hparts₂ := integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (fun x _ => hq x) (fun x hx => logTermSlope_hasDerivAt (hpos x hx))
    (hp_cont.intervalIntegrable _ _) hf''.intervalIntegrable
  rw [show q a = 0 by simp [q], show q (a + 1) = 0 by simp [q],
    zero_mul, zero_mul, sub_self, zero_sub] at hparts₂
  have hkernel : (∫ x in a..a + 1, -q x * logTermCurvature x) =
      (logTerm a + logTerm (a + 1)) / 2 - ∫ x in a..a + 1, logTerm x := by
    simp_rw [neg_mul, intervalIntegral.integral_neg, hparts₂]
    linarith only [hparts₁]
  have hq_range (x : ℝ) (hx : x ∈ Icc a (a + 1)) : 0 ≤ -q x ∧ -q x ≤ 1 / 8 := by
    dsimp [q]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
    · nlinarith only [sq_nonneg (x - a - 1 / 2)]
  have hcurv (x : ℝ) (hx : x ∈ Icc a (a + 1)) : 0 ≤ logTermCurvature x :=
    logTermCurvature_nonneg (ha.trans_le hx.1) (hl.trans (Real.log_le_log ha hx.1))
  rw [← hkernel]
  constructor
  · exact integral_nonneg hab (fun x hx => mul_nonneg (hq_range x hx).1 (hcurv x hx))
  · have h := integral_mono_on (μ := volume) hab ((hq_cont.neg.continuousOn.mul hf'').intervalIntegrable)
      (hf''.intervalIntegrable.const_mul (1 / 8 : ℝ))
      (fun x hx => mul_le_mul_of_nonneg_right (hq_range x hx).2 (hcurv x hx))
    rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
      (fun x hx => logTermSlope_hasDerivAt (hpos x hx)) hf''.intervalIntegrable] at h
    exact h.trans_eq (by ring)

private theorem three_halves_le_log {x : ℝ} (hx : 8 ≤ x) : (3 / 2 : ℝ) ≤ Real.log x := by
  apply le_trans _ (Real.log_le_log (by norm_num : (0 : ℝ) < 8) hx)
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_gt_d9]

private theorem mid_increment (n : ℕ) (hn : 1025 ≤ n) :
    0 ≤ stieltjesGamma1Mid (n + 1) - stieltjesGamma1Mid n ∧
    stieltjesGamma1Mid (n + 1) - stieltjesGamma1Mid n ≤
      (logTermSlope (↑(n + 1)) - logTermSlope n) / 8 := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos (x : ℝ) (hx : x ∈ uIcc (n : ℝ) ((n : ℝ) + 1)) : 0 < x :=
    hn0.trans_le ((uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) ▸ hx).1)
  have hlog : (∫ x in (n : ℝ)..(n : ℝ) + 1, logTerm x) =
      (Real.log ((n : ℝ) + 1)) ^ 2 / 2 - (Real.log n) ^ 2 / 2 := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (Real.log t) ^ 2 / 2)
    · intro x hx
      have hx0 := (hpos x hx).ne'
      unfold logTerm
      convert ((Real.hasDerivAt_log hx0).pow 2).div_const 2 using 1
      field_simp [hx0]
      ring
    · exact (show ContinuousOn logTerm (uIcc (n : ℝ) ((n : ℝ) + 1)) from
        fun x hx => (logTerm_hasDerivAt (hpos x hx)).continuousAt.continuousWithinAt).intervalIntegrable
  have hstep : stieltjesGamma1Mid (n + 1) - stieltjesGamma1Mid n =
      (logTerm n + logTerm ((n : ℝ) + 1)) / 2 - ∫ x in (n : ℝ)..(n : ℝ) + 1, logTerm x := by
    rw [hlog]
    unfold stieltjesGamma1Mid stieltjesGamma1Seq logTerm
    rw [Finset.sum_range_succ]
    push_cast
    field_simp [hn0.ne', hn1.ne']
    ring
  rw [hstep, Nat.cast_add, Nat.cast_one]
  exact trapezoid_error hn0 (three_halves_le_log hn8)

/-- Telescope the local Euler–Maclaurin bounds and pass to the same Stieltjes limit. -/
private theorem stieltjes_mid_tail :
    stieltjesGamma1Mid 1025 ≤ stieltjesGamma1 ∧
    stieltjesGamma1 ≤ stieltjesGamma1Mid 1025 + 7 / (8 * (1025 : ℝ) ^ 2) := by
  have hfinite (k : ℕ) : 0 ≤ stieltjesGamma1Mid (1025 + k) - stieltjesGamma1Mid 1025 ∧
      stieltjesGamma1Mid (1025 + k) - stieltjesGamma1Mid 1025 ≤
        (logTermSlope (↑(1025 + k)) - logTermSlope 1025) / 8 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        have h := mid_increment (1025 + k) (by omega)
        rw [show 1025 + k.succ = (1025 + k) + 1 by omega]
        exact ⟨by linarith only [ih.1, h.1], by linarith only [ih.2, h.2]⟩
  have hlim := tendsto_stieltjesGamma1Mid.comp (tendsto_add_atTop_nat 1025)
  simp only [Function.comp_def, Nat.add_comm _ 1025] at hlim
  constructor
  · exact ge_of_tendsto' hlim (fun k => sub_nonneg.mp (hfinite k).1)
  · apply le_of_tendsto' hlim
    intro k
    have hk : (8 : ℝ) ≤ ↑(1025 + k : ℕ) := by exact_mod_cast (show 8 ≤ 1025 + k by omega)
    have hs : logTermSlope (↑(1025 + k : ℕ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [three_halves_le_log hk]) (sq_nonneg _)
    have hlog : Real.log 1025 ≤ 8 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1025)
        (by norm_num : (1025 : ℝ) ≤ 2 ^ (11 : ℕ))
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h, Real.log_two_lt_d9]
    have hstart : -logTermSlope 1025 / 8 ≤ 7 / (8 * (1025 : ℝ) ^ 2) := by
      unfold logTermSlope
      norm_num
      linarith only [hlog]
    linarith only [(hfinite k).2, hs, hstart]

/-- Certified enclosure for the first Stieltjes constant. -/
theorem stieltjes_gamma1_enclosure :
    -(7281632 / 100000000 : ℝ) < stieltjesGamma1 ∧
      stieltjesGamma1 < -(7281532 / 100000000 : ℝ) := by
  have hb0 : Encloses stieltjesBlk0_512Iv
      (∑ k ∈ Finset.range 512, Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add] using stieltjesBlockEval_sound stieltjesBlk0_512_checked
  have hb1 := stieltjesBlockEval_sound stieltjesBlk1_513_checked
  have hp : Encloses (NIV.add stieltjesBlk0_512Iv stieltjesBlk1_513Iv)
      (∑ k ∈ Finset.range 1025, Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) := by
    have hsplit : (1025 : ℕ) = 512 + 513 := rfl
    rw [hsplit, Finset.sum_range_add]
    convert encloses_add hb0 hb1 using 2
    apply Finset.sum_congr rfl
    intro k _; push_cast <;> ring
  have hs := stieltjesSub1025_checked
  unfold stieltjesSub1025Eval at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨l, hl, sq, hsq, tr, htr, ho⟩ := hs
  have ho_eq : NIV.add sq tr = stieltjesSub1025Iv := Option.some.inj ho
  have hl' := encloses_sharpLogPosNat hl
  have hsq' := encloses_div (encloses_mul hl' hl') (encloses_ofNat 2) hsq
  have htr' := encloses_div hl' (encloses_ofNat 2050) htr
  have hsub := encloses_add hsq' htr'
  rw [ho_eq] at hsub
  norm_num only [Nat.cast_ofNat] at hp hsub
  have hp_lo := hp.1
  have hp_hi := hp.2
  have hs_lo := hsub.1
  have hs_hi := hsub.2
  change (23959982250549639154 : ℝ) ≤
    (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 at hp_lo
  change (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 ≤
    (23959982250549642414 : ℝ) at hp_hi
  change (24032798566582386060 : ℝ) ≤
    ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) * 1000000000000000000 at hs_lo
  change ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) * 1000000000000000000 ≤
    (24032798566582390576 : ℝ) at hs_hi
  have hmid_eq : stieltjesGamma1Mid 1025 =
      (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) -
        ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) := by
    unfold stieltjesGamma1Mid stieltjesGamma1Seq
    simp only [Nat.cast_ofNat, pow_two, show (2 : ℝ) * 1025 = 2050 by norm_num]
    ring
  have htail := stieltjes_mid_tail
  rw [hmid_eq] at htail
  norm_num at htail
  constructor
  · linarith only [hp_lo, hs_hi, htail.1]
  · linarith only [hp_hi, hs_lo, htail.2]

/-- The first Stieltjes constant lies in an interval of width one millionth. -/
theorem SharpBounds.gamma1_width_at :
    SharpBounds.StieltjesGamma1WidthAt JacobsthalFormal.stieltjesGamma1 (1 / 1000000 : ℝ) := by
  obtain ⟨lower, upper⟩ := stieltjes_gamma1_enclosure
  refine ⟨-(7281632 / 100000000 : ℝ), -(7281532 / 100000000 : ℝ), lower.le, upper.le, ?_⟩
  norm_num

#print axioms SharpBounds.gamma1_width_at

namespace SharpBounds

/-- Certified rational enclosure width W for the first Stieltjes constant γ₁, pinned via its exact limit. -/
def StieltjesGamma1Width (W : ℝ) : Prop :=
  0 < W ∧ ∃ (gamma1 : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) / (k : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2)
      Filter.atTop (nhds gamma1) ∧
    (lo : ℝ) ≤ gamma1 ∧ gamma1 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.StieltjesGamma1Width (1 / 1000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := stieltjes_gamma1_enclosure
  refine ⟨by norm_num, JacobsthalFormal.stieltjesGamma1,
    -(7281632 / 100000000 : ℚ), -(7281532 / 100000000 : ℚ), ?_, ?_, ?_, ?_⟩
  · apply JacobsthalFormal.tendsto_stieltjesGamma1Seq.congr'
    filter_upwards [] with n
    unfold JacobsthalFormal.stieltjesGamma1Seq
    congr 1
    apply Finset.sum_bij (fun k _ => k + 1)
    · intro k hk
      exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
    · intro a ha b hb h
      omega
    · intro k hk
      obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      simp
  · push_cast
    exact hlo.le
  · push_cast
    exact hhi.le
  · norm_num

#print axioms SharpBounds.target_bound
