import Pass72LogHead
import Pass72Finite

namespace TwinBrunSieve.Certificate72

theorem log_upper : UpperLogs (fun n => Real.log n) := by
  intro p b hp hb
  have h : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
  exact ⟨Real.log_natCast_nonneg p,
    (Real.log_le_log h (by exact_mod_cast hb)).trans (Certificate71.log_bounds (n:=b) (by omega)).2⟩

theorem log_slope_increment :
    slopeSum (fun n => Real.log n) 1800005-slopeSum (fun n => Real.log n) 179999 ≤
      (10312374415:ℝ)/10^15 := (finite_moment_increments log_upper).1

theorem log_curvature_increment :
    curveSum (fun n => Real.log n) 1800005-curveSum (fun n => Real.log n) 179999 ≤
      (530492795469:ℝ)/10^15 := (finite_moment_increments log_upper).2

theorem log_three_bounds : (1098612288502:ℝ)/10^12 ≤ Real.log 3 ∧ Real.log 3 ≤ (1098612289044:ℝ)/10^12 := by
  have h1:= (Certificate71.log_bounds (n:=9) (by decide)).1
  have h2:= (Certificate71.log_bounds (n:=3) (by decide)).2
  have h9 : Certificate71.logLo 9 = 2197224577004 := by decide +kernel
  have h3 : Certificate71.logHi 3 = 1098612289044 := by decide +kernel
  rw [h9] at h1
  rw [h3] at h2
  have he : Real.log 9 = 2*Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num,Real.log_pow]; norm_num
  norm_num only [Certificate71.scale,Nat.cast_ofNat] at h1 h2
  constructor <;> linarith only [h1,h2,he]
end TwinBrunSieve.Certificate72


