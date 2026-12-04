import Pass90NearSequences
import Pass90BinGeometry
import Pass90Global

namespace TwinBrunSieve.Certificate90Fourier
open Filter Topology Certificate76

theorem regularQ_sq {y : ℝ} (hy : 0≤y) : (16/49)*(regularQ y)^2=y/6 := by
  unfold regularQ
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem regularQ_positive {y : ℝ} (hy : 0<y) : 0<regularQ y := by unfold regularQ; positivity

noncomputable def scaleLog := Real.log (7/4)-Real.log 6/2
theorem regularQ_log {y : ℝ} (hy : 0<y) : Real.log (regularQ y)=Real.log y/2+scaleLog := by
  unfold regularQ scaleLog
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne',Real.log_sqrt (by positivity),
    Real.log_div hy.ne' (by norm_num)]
  ring

end TwinBrunSieve.Certificate90Fourier
