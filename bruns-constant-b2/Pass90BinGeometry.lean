import Pass90BinCalibration
import Pass90AngularWindow
import Mathlib.Data.Real.Pi.Bounds

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set

theorem regular_weight_antitone {a v : ℝ} (ha : 0≤a) (hav : a≤v) :
    linearWeight regularTheta v ≤ linearWeight regularTheta a := by
  have hv := ha.trans hav
  have hd := kernelDenom_pos (by norm_num : 0<regularTheta) (by norm_num) ha
  have hd' := kernelDenom_pos (by norm_num : 0<regularTheta) (by norm_num) hv
  unfold linearWeight
  rw [div_le_div_iff₀ hd' hd]
  unfold kernelDenom regularTheta
  nlinarith only [hav]

theorem angularCap_bounds (j : ℕ) :
    (0:ℝ)≤angularCap j ∧ (angularCap j:ℝ)≤16 := by
  unfold angularCap
  push_cast
  have h := min_le_left 12560 (16*314159*(512-j)/(4900*j))
  have hl : (0:ℝ) ≤ (min 12560 (16*314159*(512-j)/(4900*j)):ℕ) := Nat.cast_nonneg _
  have hu : ((min 12560 (16*314159*(512-j)/(4900*j)):ℕ):ℝ) ≤ 12560 := by exact_mod_cast h
  constructor <;> push_cast at * <;> linarith

theorem angularCap_fit {Q q v : ℝ} (hQ : 0<Q) (hq : 0<q) (hv : v=q/Q) {j : ℕ}
    (hj : 2≤j) (hj' : j≤256) (hbin : v≤(j:ℝ)/256) :
    (angularCap j:ℝ) ≤ 2*Real.pi*(16/49*Q^2)*fareyRadiusStar Q q := by
  have hj0 : 0<(j:ℝ) := by exact_mod_cast (by omega : 0<j)
  have hv0 : 0<v := hv ▸ div_pos hq hQ
  have hv1 : v≤1 := hbin.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hj')
  have hl := Nat.cast_div_le (α:=ℝ) (m:=16*314159*(512-j)) (n:=4900*j)
  have ht : ((min 12560 (16*314159*(512-j)/(4900*j)):ℕ):ℝ) ≤ (16*314159*(512-j)/(4900*j):ℕ) :=
    Nat.cast_le.mpr (min_le_right _ _)
  have he : (angularCap j:ℝ) = ((min 12560 (16*314159*(512-j)/(4900*j)):ℕ):ℝ)/1000 := by
    unfold angularCap; push_cast; rfl
  rw [he]
  have hu := ht.trans hl
  push_cast [Nat.cast_sub (by omega : j≤512)] at hu
  have hjR : (j:ℝ)≤256 := by exact_mod_cast hj'
  have hx : 0 ≤ 512-(j:ℝ) := by linarith
  have hpi := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6] : (314159:ℝ)/100000≤Real.pi) hx
  have hgeom : (512-(j:ℝ))*v ≤ j*(2-v) := by linarith only [hbin]
  have hmul := mul_le_mul_of_nonneg_left hgeom Real.pi_pos.le
  have hfac : 2*Real.pi*(16/49*Q^2)*fareyRadiusStar Q q = 16*Real.pi*(2-v)/(49*v) := by
    rw [hv]; unfold fareyRadiusStar
    field_simp [hQ.ne',hq.ne'] <;> ring
  rw [hfac]
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
  have hscaled := (le_div_iff₀ (show 0<4900*(j:ℝ) by positivity)).mp hu
  have hbound := mul_le_mul_of_nonneg_right hscaled hv0.le
  have hpi' := mul_le_mul_of_nonneg_right hpi hv0.le
  apply le_of_mul_le_mul_right (a:=(j:ℝ)) _ hj0
  push_cast
  norm_num1
  nlinarith only [hbound,hmul,hpi']

theorem regular_weight_exact {Q q : ℝ} (hQ : 0<Q) (hq : 0<q) (hqQ : q≤Q) :
    (16/49*Q^2)/(16/49*Q^2+(8988/10000)/fareyRadiusStar Q q) = linearWeight regularTheta (q/Q) := by
  have hv := div_nonneg hq.le hQ.le
  have hr := fareyRadiusStar_pos hq hqQ
  have hcost : 0 < 16/49*Q^2+(8988/10000)/fareyRadiusStar Q q := by positivity
  have hd := kernelDenom_pos (by norm_num : 0<regularTheta) (by norm_num) hv
  unfold linearWeight
  rw [div_eq_div_iff hcost.ne' hd.ne']
  unfold regularTheta kernelDenom fareyRadiusStar
  have h2 : 2*Q-q ≠ 0 := by linarith
  field_simp [h2,hQ.ne',hq.ne'] <;> ring
end TwinBrunSieve.Certificate90Fourier
