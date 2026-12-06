import Mathlib.Algebra.Order.Floor.Semifield
import JacobsthalFormal.PrimePsiFactorialV215
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def factorialMain (x : ℝ) : ℝ := x*Real.log x-x

theorem factorialMain_difference_bounds {a b : ℝ} (ha : 1≤a) (hab : a≤b) :
    0≤factorialMain b-factorialMain a ∧
      factorialMain b-factorialMain a≤(b-a)*Real.log b := by
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := ha0.trans_le hab
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  rw [Real.log_div ha0.ne' hb0.ne'] at h2
  have h1' := mul_le_mul_of_nonneg_left h1 ha0.le
  have h2' := mul_le_mul_of_nonneg_left h2 hb0.le
  have e1 : a*(b/a-1)=b-a := by field_simp <;> ring
  have e2 : b*(a/b-1)=a-b := by field_simp <;> ring
  rw [e1] at h1'
  rw [e2] at h2'
  have hp := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  unfold factorialMain
  constructor <;> nlinarith

/-- Real-input Stirling bounds, with the complete floor discrepancy retained. -/
theorem log_factorial_floor_bounds {x : ℝ} (hx : 1≤x) :
    factorialMain x+1-Real.log x≤Real.log (Nat.factorial ⌊x⌋₊:ℝ) ∧
    Real.log (Nat.factorial ⌊x⌋₊:ℝ)≤factorialMain x+1+Real.log x := by
  have hn : 1≤⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hnR : (1:ℝ)≤⌊x⌋₊ := by exact_mod_cast hn
  have hnx := Nat.floor_le (by linarith : 0≤x)
  have hgap := Nat.lt_floor_add_one x
  obtain ⟨hF0,hF⟩ := factorialMain_difference_bounds hnR hnx
  have hl := log_factorial_lower ⌊x⌋₊ hn
  have hu := log_factorial_upper ⌊x⌋₊ hn
  have hlog := Real.log_le_log (by linarith : (0:ℝ)<⌊x⌋₊) hnx
  have hgaplog : (x-(⌊x⌋₊:ℝ))*Real.log x≤Real.log x := by
    have h := mul_le_mul_of_nonneg_right (show x-(⌊x⌋₊:ℝ)≤1 by linarith) (Real.log_nonneg hx)
    simpa using h
  unfold factorialMain at *
  constructor <;> linarith

theorem log_factorial_div_bounds {n k : ℕ} (hk : 1≤k) (hkn : k≤n) :
    factorialMain ((n:ℝ)/k)+1-Real.log ((n:ℝ)/k)≤Real.log ((n/k).factorial:ℝ) ∧
    Real.log ((n/k).factorial:ℝ)≤factorialMain ((n:ℝ)/k)+1+Real.log ((n:ℝ)/k) := by
  have hk0 : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hx : (1:ℝ)≤(n:ℝ)/k := (le_div_iff₀ hk0).mpr (by simpa using (show (k:ℝ)≤n by exact_mod_cast hkn))
  have h := log_factorial_floor_bounds hx
  simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using h

end
end JacobsthalFormal
