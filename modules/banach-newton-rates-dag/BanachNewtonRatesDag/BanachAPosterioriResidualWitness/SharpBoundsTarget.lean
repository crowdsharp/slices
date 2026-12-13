import BanachNewtonRatesDag.Specs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace BanachNewtonRatesDag.BanachAPosterioriResidualWitness


theorem banach_aposteriori_ok : BanachNewtonRatesDag.Specs.BanachAPosterioriResidualWitnessSpec := by
  intro d q T x xstar hq hq₁ hlip hfix hstep k hk
  let D (u v : Fin d → ℝ) := Real.sqrt (∑ i : Fin d, (u i - v i) ^ 2)
  have symm (u v : Fin d → ℝ) : D u v = D v u := by
    unfold D
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have tri (u v w : Fin d → ℝ) : D u w ≤ D u v + D v w := by
    have h := norm_add_le
      (WithLp.toLp 2 (fun i => u i - v i) : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (fun i => v i - w i))
    simpa [D, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, sub_add_sub_cancel] using h
  have hx : x k = T (x (k - 1)) := by
    have h := hstep (k - 1)
    rwa [Nat.sub_add_cancel hk] at h
  have he : D (x k) xstar ≤ q * D (x (k - 1)) xstar := by
    have h := hlip (x (k - 1)) xstar
    change D (T (x (k - 1))) (T xstar) ≤ q * D (x (k - 1)) xstar at h
    simpa only [hfix, ← hx] using h
  have hbound := he.trans
    (mul_le_mul_of_nonneg_left (tri (x (k - 1)) (x k) xstar) hq)
  rw [symm (x (k - 1)) (x k)] at hbound
  change D (x k) xstar ≤ (q / (1-q)) * D (x k) (x (k - 1))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hq₁)).2
  linarith only [hbound, show D (x k) xstar * (1 - q) =
    D (x k) xstar - q * D (x k) xstar by ring,
    show q * (D (x k) (x (k - 1)) + D (x k) xstar) =
      q * D (x k) (x (k - 1)) + q * D (x k) xstar by ring]

end BanachNewtonRatesDag.BanachAPosterioriResidualWitness
