import Pass57KernelCorrection
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

namespace TwinBrunSieve.Certificate57
open Set MeasureTheory Filter Topology
open scoped FourierTransform
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56

theorem inverse_square_length_tendsto_zero (c : ℝ) :
    Tendsto (fun ell : ℝ => c/ell^2) atTop (𝓝 0) :=
  (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_div_atTop c

end TwinBrunSieve.Certificate57
