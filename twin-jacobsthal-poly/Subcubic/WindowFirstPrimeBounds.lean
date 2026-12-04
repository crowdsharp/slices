import Subcubic.WindowFirstWeight

/-! The actual first-regime F-weighted prime sum, including the endpoint
error, bounded by the previously kernel-checked integral certificates. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

noncomputable def windowFirstEndpointUpper (w : SieveWindow) : ℝ :=
  (1+sievePrimitiveUpper (w.s-4))*betaWeight w.τ w.k₂ 1 w.b₀

noncomputable def windowFirstPrimeError (w : SieveWindow) (X : ℝ) : ℝ :=
  10/(w.b₀*Real.log X)^3*windowFirstEndpointUpper w

theorem window_first_endpoint_upper {w : SieveWindow} (hw : WindowAdmissible w) :
    windowFirstWeight w w.b₀ ≤ windowFirstEndpointUpper w := by
  have hp := (sieveNumerator_polynomial_bounds
    (window_first_argument_bounds hw ⟨le_rfl,hw.first_lt_three.le⟩)).2
  rw [(window_first_argument_endpoints hw).1] at hp
  have he : w.s-1-3 = w.s-4 := by ring
  rw [he] at hp
  dsimp only [windowFirstWeight]
  rw [(window_first_argument_endpoints hw).1]
  exact mul_le_mul_of_nonneg_right hp
    (betaWeight_nonneg hw.k₂_pos (by norm_num) hw.end_lt_tau
      (hw.first_lt_three.trans (hw.three_lt_split.trans hw.split_lt_end)).le)

theorem window_first_endpoint_upper_nonneg {w : SieveWindow} (hw : WindowAdmissible w) :
    0 ≤ windowFirstEndpointUpper w :=
  (window_first_weight_nonneg hw ⟨le_rfl,hw.first_lt_three.le⟩).trans
    (window_first_endpoint_upper hw)

theorem window_first_prime_error_nonneg {w : SieveWindow} (hw : WindowAdmissible w)
    {X : ℝ} (hX : w.N ≤ X) : 0 ≤ windowFirstPrimeError w X := by
  exact mul_nonneg (div_nonneg (by norm_num)
    (pow_nonneg (mul_nonneg (window_boundaries_positive hw).1.le
      (Real.log_pos (window_base_gt_one hw hX)).le) _))
    (window_first_endpoint_upper_nonneg hw)

theorem window_first_prime_summand {w : SieveWindow} (hw : WindowAdmissible w)
    {γ X p : ℝ} {F f : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hX : w.N ≤ X) (hp : p ∈ Icc (X^w.b₀) (X^w.b₃)) :
    (1-Real.log p/Real.log (X^w.bEnd))*
        F (Real.log (X^w.τ/p)/Real.log (X^w.b₀))/p =
      (2*Real.exp γ/w.k₁)*(windowFirstWeight w (logRatio X p)/p) := by
  have hx := window_base_gt_one hw hX
  have hx0 : 0 < X := by linarith
  have hp0 := (Real.rpow_pos_of_pos hx0 w.b₀).trans_le hp.1
  have hb := logRatio_mem_Icc hx hp
  have hu := window_first_argument_bounds hw hb
  have hbτ := hb.2.trans_lt (hw.three_lt_split.trans (hw.split_lt_end.trans hw.end_lt_tau))
  have he : 1-Real.log p/Real.log (X^w.bEnd) = 1-w.k₂*logRatio X p := by
    dsimp [logRatio,SieveWindow.bEnd]
    rw [Real.log_rpow hx0]
    field_simp [(Real.log_pos hx).ne',hw.k₂_pos.ne']
    ring
  rw [he,window_reduced_log_ratio hw hX hp0]
  change (1-w.k₂*logRatio X p)*F (windowFirstArgument w (logRatio X p))/p = _
  rw [hform.upper_extended _ hu.1 (by linarith [hu.2])]
  dsimp [extendedSieveF,windowFirstWeight,windowFirstArgument,betaWeight]
  field_simp [hw.k₁_pos.ne',hp0.ne',(sub_pos.mpr hbτ).ne']
  <;> ring

theorem tableWindow_first_prime_main_integral (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {γ X : ℝ} {F f : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ primeWindow (X^(tableWindow i).b₀) (X^(tableWindow i).b₃),
      logWeight (X^(tableWindow i).bEnd) p*
        F (Real.log (X^(tableWindow i).τ/p)/Real.log (X^(tableWindow i).b₀))/p) ≤
      (Real.exp γ/(tableWindow i).k₁)*
        ((∫ b in (tableWindow i).b₀..(tableWindow i).b₃, windowFirstKernel (tableWindow i) b)+
          windowFirstPrimeError (tableWindow i) X) := by
  let w := tableWindow i
  have hw : WindowAdmissible w := tableWindow_admissible i
  have h := tableWindow_first_weight_prime_bound i hgreaves hprime hX
  have he : 0 ≤ 5/(w.b₀*Real.log X)^3 :=
    div_nonneg (by norm_num) (pow_nonneg (mul_nonneg (window_boundaries_positive hw).1.le
      (Real.log_pos (window_base_gt_one hw hX)).le) _)
  have hh := h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (window_first_endpoint_upper hw) he) _)
  have hc : 0 ≤ 2*Real.exp γ/w.k₁ :=
    div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos γ).le) hw.k₁_pos.le
  have hm := mul_le_mul_of_nonneg_left hh hc
  rw [Finset.mul_sum] at hm
  convert hm using 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hb := mem_primeWindow.mp hp
    exact window_first_prime_summand hw hform hX ⟨hb.2.1,hb.2.2.le⟩
  · dsimp [windowFirstPrimeError]
    ring

theorem tableWindow_first_prime_main (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {γ X : ℝ} {F f : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ primeWindow (X^(tableWindow i).b₀) (X^(tableWindow i).b₃),
      logWeight (X^(tableWindow i).bEnd) p*
        F (Real.log (X^(tableWindow i).τ/p)/Real.log (X^(tableWindow i).b₀))/p) <
      (Real.exp γ/(tableWindow i).k₁)*
        (tableFirstIntegralUpper i+windowFirstPrimeError (tableWindow i) X) :=
  (tableWindow_first_prime_main_integral i hgreaves hprime hform hX).trans_lt
    (mul_lt_mul_of_pos_left (add_lt_add_right (tableFirstIntegralUpper_valid i) _)
      (div_pos (Real.exp_pos γ) (tableWindow_admissible i).k₁_pos))

end Subcubic
