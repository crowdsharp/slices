import Pass90PeakIntegral
import Pass90RealArc

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
noncomputable def angularScale (y : ℝ) := 2*Real.pi*(y/6)

private theorem square_loss {s p e : ℝ} (hs : 0≤s) (hs1 : s≤1) (hp : 0≤p) (he : 0≤e)
    (h : s-e≤p) : s^2-2*e ≤ p^2 := by
  by_cases hle : s≤p
  · linarith [pow_le_pow_left₀ hs hle 2]
  · have ht : 0≤s-p := (sub_pos.mpr (lt_of_not_ge hle)).le
    have hh := mul_le_mul (le_refl (s-p)) (show s+p≤2 by linarith) (add_nonneg hs hp) ht
    nlinarith only [hh,h]

end TwinBrunSieve.Certificate90Fourier
