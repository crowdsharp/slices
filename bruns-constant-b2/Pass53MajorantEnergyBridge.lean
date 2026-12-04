import Pass53SmallTwinTail
import Pass51MajorantBandwidth
import Pass47CertifiedEnergy
import TwinBrunSieve.CenteredMajorantCore

namespace TwinBrunSieve.Certificate53
open MeasureTheory Set
open Certificate50

/-- The precise remaining analytic obligation for the already constructed family.
This definition is a hypothesis, not an asserted or proved energy estimate. -/
def ActualMajorantEnergyBound (c : ℝ) : Prop :=
  ∀ ell : ℝ, 0 ≤ ell →
    (∫ x : ℝ, (intervalMajorant (-ell/2) (ell/2) x)^2) ≤ ell+c

theorem actualMajorantEnergyBound_mono {c d : ℝ}
    (hc : ActualMajorantEnergyBound c) (hcd : c ≤ d) : ActualMajorantEnergyBound d := by
  intro ell hell
  exact (hc ell hell).trans (add_le_add_left hcd ell)

/-- Continuity, integrability, bandwidth and closed-interval domination are
already proved. Only the displayed uniform squared-energy estimate is supplied. -/
theorem centeredUnitMajorants_of_actual_energy {c : ℝ}
    (he : ActualMajorantEnergyBound c) : CenteredUnitMajorants c := by
  intro ell hell
  refine ⟨fun x : ℝ => (intervalMajorant (-ell/2) (ell/2) x : ℂ),
    Complex.continuous_ofReal.comp (intervalMajorant_continuous _ _),
    (intervalMajorant_integrable (by linarith : -ell/2 ≤ ell/2)).ofReal,
    ?_,?_,?_⟩
  · intro v hv
    exact Certificate51.centeredMajorant_fourier_eq_zero hell hv
  · simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using he ell hell
  · intro x hx
    exact intervalMajorant_majorizes hx

theorem intervalFourierMajorants_of_actual_energy {c : ℝ}
    (he : ActualMajorantEnergyBound c) : IntervalFourierMajorants c :=
  (intervalFourierMajorants_iff_centered c).mpr (centeredUnitMajorants_of_actual_energy he)

end TwinBrunSieve.Certificate53
