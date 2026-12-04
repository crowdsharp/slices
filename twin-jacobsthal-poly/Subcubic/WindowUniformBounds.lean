import Subcubic.WindowSieveApplications

/-! Endpoint transfers for every Table 9 window. The logarithmic error
scales decrease uniformly, including on the two unbounded final windows. -/
namespace Subcubic

theorem window_log_base_large {w : SieveWindow} (hw : WindowAdmissible w) :
    (50 : ℝ) < Real.log w.N := by
  have hbase : (2 : ℝ)^100 ≤ w.N := by
    have h := hw.base_large
    norm_num at h ⊢
    linarith only [h]
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2^100) hbase
  rw [Real.log_pow] at hl
  have h2 := Oppermann.Window2.log_two_bounds.1
  norm_num at hl
  linarith only [hl,h2]

theorem tableWindow_decay_exponents (i : Fin 10) :
    (1/50 : ℝ) ≤ (tableWindow i).θ-(tableWindow i).τ ∧
    (1/50 : ℝ) ≤ (tableWindow i).θ-(tableWindow i).bSp ∧
    (1/50 : ℝ) ≤ (tableWindow i).θ-1/2 := by
  fin_cases i <;> norm_num [tableWindow,SieveWindow.θ,SieveWindow.τ,SieveWindow.bSp]

theorem window_decay_threshold {w : SieveWindow} (hw : WindowAdmissible w)
    {δ : ℝ} (hδ : (1/50 : ℝ) ≤ δ) : 1 < δ*Real.log w.N := by
  have hl := window_log_base_large hw
  have hm := mul_le_mul_of_nonneg_right hδ (by linarith : 0 ≤ Real.log w.N)
  linarith only [hl,hm]

theorem window_decay_log_endpoint {w : SieveWindow} (hw : WindowAdmissible w)
    {δ X : ℝ} (hδ : (1/50 : ℝ) ≤ δ) (hX : w.N ≤ X) :
    X^(-δ)*Real.log X ≤ w.N^(-δ)*Real.log w.N := by
  simpa only [one_mul] using Oppermann.decay_log_le_endpoint
    (ρ := 1) (by norm_num) (by linarith [hw.base_large] : 0 < w.N)
    (by linarith : 0 < δ) (window_decay_threshold hw hδ) hX

theorem tableWindow_error_scales_endpoint (i : Fin 10) {X : ℝ}
    (hX : (tableWindow i).N ≤ X) :
    X^(-((tableWindow i).θ-(tableWindow i).τ))*Real.log X ≤
      (tableWindow i).N^(-((tableWindow i).θ-(tableWindow i).τ))*Real.log (tableWindow i).N ∧
    X^(-((tableWindow i).θ-(tableWindow i).bSp))*Real.log X ≤
      (tableWindow i).N^(-((tableWindow i).θ-(tableWindow i).bSp))*Real.log (tableWindow i).N ∧
    X^(-((tableWindow i).θ-1/2))*Real.log X ≤
      (tableWindow i).N^(-((tableWindow i).θ-1/2))*Real.log (tableWindow i).N := by
  have hw := tableWindow_admissible i
  have hd := tableWindow_decay_exponents i
  exact ⟨window_decay_log_endpoint hw hd.1 hX,
    window_decay_log_endpoint hw hd.2.1 hX,window_decay_log_endpoint hw hd.2.2 hX⟩

theorem window_power_ratio_endpoint {w : SieveWindow} (hw : WindowAdmissible w)
    {a X : ℝ} (ha : a ≤ w.θ) (hX : w.N ≤ X) :
    X^a/X^w.θ ≤ w.N^(a-w.θ) := by
  have hn : 0 < w.N := by linarith [hw.base_large]
  have hx := hn.trans_le hX
  rw [← Real.rpow_sub hx]
  exact Real.rpow_le_rpow_of_nonpos hn hX (sub_nonpos.mpr ha)

theorem window_power_log_ratio_endpoint {w : SieveWindow} (hw : WindowAdmissible w)
    {a X : ℝ} (ha : (1/50 : ℝ) ≤ w.θ-a) (hX : w.N ≤ X) :
    X^a*Real.log X/X^w.θ ≤ w.N^(a-w.θ)*Real.log w.N := by
  have hx : 0 < X := by linarith [window_base_gt_one hw hX]
  have h := window_decay_log_endpoint hw ha hX
  rw [neg_sub] at h
  calc
    _ = (X^a/X^w.θ)*Real.log X := by ring
    _ = X^(a-w.θ)*Real.log X := by rw [Real.rpow_sub hx]
    _ ≤ _ := h

/-- A finite window's upper endpoint improves the Selberg denominator.
This is the rigorous source of tau_sel = tau + 4c/log(X_cap). -/
theorem tableWindow_selberg_finite_cap (i : Fin 10) {X p C : ℝ}
    (hX : (tableWindow i).N ≤ X) (hp : 0 < p) (hpy : p < X^(tableWindow i).bEnd)
    (hcap : X ≤ C) :
    (((tableWindow i).τ+4*tableSelbergConstant i/Real.log C)*Real.log X-Real.log p)/4 <
      oddSelbergDenominator (Real.sqrt (X^(tableWindow i).τ/p)) := by
  have hx := window_base_gt_one (tableWindow_admissible i) hX
  have hc := hx.trans_le hcap
  have hl := Real.log_le_log (by linarith : 0 < X) hcap
  have hconst := tableSelbergConstant_positive i
  have hm := mul_le_mul_of_nonneg_left hl
    (div_nonneg (by positivity : 0 ≤ 4*tableSelbergConstant i) (Real.log_pos hc).le)
  have he : 4*tableSelbergConstant i/Real.log C*Real.log C=4*tableSelbergConstant i :=
    div_mul_cancel₀ _ (Real.log_pos hc).ne'
  have hJ := tableWindow_selberg_denominator_normalized i hX hp hpy
  nlinarith only [hm,he,hJ]

end Subcubic
