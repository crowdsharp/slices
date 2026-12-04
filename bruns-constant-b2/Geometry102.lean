import BinsData102
import Amplitude98

namespace TwinBrunSieve.Certificate102
open Certificate76 Certificate90Fourier MeasureTheory Set
theorem angularCap_bounds (j : ℕ) :
    (0:ℝ)≤angularCap j ∧ (angularCap j:ℝ)≤32 := by
  unfold angularCap
  push_cast
  have h := min_le_left 32000 (16*314159*(1024-j)/(4900*j))
  have hl : (0:ℝ) ≤ (min 32000 (16*314159*(1024-j)/(4900*j)):ℕ) := Nat.cast_nonneg _
  have hu : ((min 32000 (16*314159*(1024-j)/(4900*j)):ℕ):ℝ) ≤ 32000 := by exact_mod_cast h
  constructor <;> push_cast at * <;> linarith

theorem angularCap_fit {Q q v : ℝ} (hQ : 0<Q) (hq : 0<q) (hv : v=q/Q) {j : ℕ}
    (hj : 2≤j) (hj' : j≤512) (hbin : v≤(j:ℝ)/512) :
    (angularCap j:ℝ) ≤ 2*Real.pi*(16/49*Q^2)*fareyRadiusStar Q q := by
  have hj0 : 0<(j:ℝ) := by exact_mod_cast (by omega : 0<j)
  have hv0 : 0<v := hv ▸ div_pos hq hQ
  have hv1 : v≤1 := hbin.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hj')
  have hl := Nat.cast_div_le (α:=ℝ) (m:=16*314159*(1024-j)) (n:=4900*j)
  have ht : ((min 32000 (16*314159*(1024-j)/(4900*j)):ℕ):ℝ) ≤ (16*314159*(1024-j)/(4900*j):ℕ) :=
    Nat.cast_le.mpr (min_le_right _ _)
  have he : (angularCap j:ℝ) = ((min 32000 (16*314159*(1024-j)/(4900*j)):ℕ):ℝ)/1000 := by
    unfold angularCap; push_cast; rfl
  rw [he]
  have hu := ht.trans hl
  push_cast [Nat.cast_sub (by omega : j≤1024)] at hu
  have hjR : (j:ℝ)≤512 := by exact_mod_cast hj'
  have hx : 0 ≤ 1024-(j:ℝ) := by linarith
  have hpi := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6] : (314159:ℝ)/100000≤Real.pi) hx
  have hgeom : (1024-(j:ℝ))*v ≤ j*(2-v) := by linarith only [hbin]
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

end TwinBrunSieve.Certificate102
