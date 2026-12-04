import Pass90ArcLower
import Pass68Global

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
open scoped BigOperators FourierTransform
local notation "𝕋" => AddCircle (1 : ℝ)

noncomputable def originEnergy (s : Finset ℤ) (r : ℝ) : ℝ :=
  ∫ x in Metric.ball (0:𝕋) r, ‖sieveFourierPolynomial s (fun _ => 1) x‖^2 ∂AddCircle.haarAddCircle

theorem vaaler_origin_energy {t L r : ℝ} (hL : 0≤L) (hr : 0<r) (hr' : r≤1/2)
    (s : Finset ℤ) (hs : ∀ n∈s, (n:ℝ)∈Icc t (t+L)) :
    (s.card:ℝ)^2/(L+(8988/10000)/r) ≤ originEnergy s r := by
  obtain ⟨F,hc,hi,hsup,hen,hmajor⟩ := Certificate68.interval_majorants_08988 t L hL r hr
  exact arc_energy_of_majorant s (bandlimitedTorusKernel hr' F hi hsup) r _
    (add_pos_of_nonneg_of_pos hL (div_pos (by norm_num) hr)) (bandlimitedTorusKernel_supported hr' F hi hsup)
    ((bandlimitedTorusKernel_energy hr' F hi hsup).le.trans hen)
    (fun n hn => bandlimitedTorusKernel_majorizes hr' F hi hc hsup (hmajor n (hs n hn)))

end TwinBrunSieve.Certificate90Fourier
