import V5MoebiusAnalytic
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V5Transfer
noncomputable section
/-- Monotone majorant of the exact Mobius-centred logarithmic scale. -/
def moebiusEnvelope (t : ℝ) : ℝ := Real.log ((29/18:ℝ)*(3*|t|+58))

theorem moebiusLogScale_le_envelope (t : ℝ) : moebiusLogScale t ≤ moebiusEnvelope t := by
  have hs : 0 < Real.sqrt (1+t^2) := Real.sqrt_pos.2 (by positivity)
  have hsa : |t| ≤ Real.sqrt (1+t^2) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hs1 : 1 ≤ Real.sqrt (1+t^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  have ha := abs_nonneg t
  have hm : moebiusOuter t ≤ (3*|t|+58)*Real.sqrt (1+t^2) := by
    unfold moebiusOuter
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hsa)]
  unfold moebiusLogScale moebiusEnvelope
  apply Real.log_le_log (by unfold moebiusOuter; positivity)
  apply (div_le_iff₀ hs).mpr
  nlinarith

theorem moebiusEnvelope_pos (t : ℝ) : 0 < moebiusEnvelope t := by
  apply Real.log_pos
  nlinarith [abs_nonneg t]

theorem moebiusEnvelope_mono_abs {u t : ℝ} (h : |u| ≤ |t|) :
    moebiusEnvelope u ≤ moebiusEnvelope t := by
  apply Real.log_le_log (by positivity)
  nlinarith

theorem moebiusEnvelope_zero_le (t : ℝ) : moebiusEnvelope 0 ≤ moebiusEnvelope t :=
  moebiusEnvelope_mono_abs (by simpa using abs_nonneg t)

theorem moebiusEnvelope_double_le (t : ℝ) : moebiusEnvelope (2*t) ≤ 2*moebiusEnvelope t := by
  let q : ℝ := (29/18)*(3*|t|+58)
  have hq : 2 ≤ q := by dsimp [q]; nlinarith [abs_nonneg t]
  have h : (29/18:ℝ)*(3*|2*t|+58) ≤ q^2 := by
    rw [abs_mul]
    norm_num
    have hh : (29/18:ℝ)*(3*(2*|t|)+58) ≤ 2*q := by dsimp [q]; ring_nf; linarith
    nlinarith
  have hh := Real.log_le_log (by positivity : (0:ℝ)<(29/18)*(3*|2*t|+58)) h
  rw [Real.log_pow] at hh
  exact hh

theorem moebiusEnvelope_nearby {u t : ℝ} (h : |u-t| ≤ 2) :
    moebiusEnvelope u ≤ 2*moebiusEnvelope t := by
  have hu : |u| ≤ |t|+2 := by
    have hh := abs_add_le (u-t) t
    rw [sub_add_cancel] at hh
    linarith
  let q : ℝ := (29/18)*(3*|t|+58)
  have hq : 2 ≤ q := by dsimp [q]; nlinarith [abs_nonneg t]
  have hp : (29/18:ℝ)*(3*|u|+58) ≤ 2*q := by dsimp [q]; nlinarith [abs_nonneg t]
  have hh := Real.log_le_log (by positivity : (0:ℝ)<(29/18)*(3*|u|+58))
    (show (29/18:ℝ)*(3*|u|+58) ≤ q^2 by nlinarith)
  rw [Real.log_pow] at hh
  exact hh

theorem moebiusEnvelope_exp_le {u : ℝ} (hu : 2≤u) :
    moebiusEnvelope (Real.exp u) ≤ bMoeb*u := by
  let q : ℝ := (29/18)*(3+21/Real.exp 1+37/(Real.exp 1)^2)
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have he : (Real.exp 1)^2 ≤ Real.exp u := by
    rw [←Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by simpa using hu)
  have hepow : Real.exp 1 ≤ (Real.exp 1)^2 := by nlinarith
  have hq : 1 < q := by
    dsimp [q]
    have h1 : 0≤21/Real.exp 1 := by positivity
    have h2 : 0≤37/(Real.exp 1)^2 := by positivity
    nlinarith
  have h58 : 58/Real.exp u ≤ 21/Real.exp 1+37/(Real.exp 1)^2 := by
    calc
      _ ≤ 58/(Real.exp 1)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) he
      _ = 21/(Real.exp 1)^2+37/(Real.exp 1)^2 := by ring
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos 1) hepow) _
  have hp : (29/18:ℝ)*(3*Real.exp u+58) ≤ Real.exp u*q := by
    rw [mul_comm (Real.exp u) q]
    apply (div_le_iff₀ (Real.exp_pos u)).mp
    calc
      _ = (29/18:ℝ)*(3+58/Real.exp u) := by field_simp <;> ring
      _ ≤ q := by dsimp [q]; nlinarith
  have hl := Real.log_le_log (by positivity : (0:ℝ)<(29/18)*(3*Real.exp u+58)) hp
  rw [Real.log_mul (Real.exp_pos u).ne' (by linarith : q≠0),Real.log_exp] at hl
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hbu : u+Real.log q ≤ bMoeb*u := by unfold bMoeb; dsimp [q] at *; nlinarith
  simpa [moebiusEnvelope,abs_of_pos (Real.exp_pos u)] using hl.trans hbu
end
end JacobsthalFormal.V5Transfer
