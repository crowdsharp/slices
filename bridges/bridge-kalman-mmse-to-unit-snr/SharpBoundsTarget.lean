/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-kalman-mmse-to-unit-snr (kalman-mmse-cramer-rao-lower-factor -> kalman-unit-snr-variance-reduction)
   Formula:  C_SNR1 = 1 / (2 * u)  (1 -> 1/2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping precision factor u to unit-SNR Kalman posterior cap 1 / (2u). -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 < u →
    ∀ (P R h : ℝ), 0 < P → 0 < R → R ≤ (h ^ 2) * P →
      ((1 / u) * (P * R) / ((h ^ 2) * P + R)) ≤ (1 / (2 * u)) * P

theorem target_bridge : target_bound := by
  intro u hu P R h hP hR hsnr
  have hD : 0 < h^2*P+R := by linarith only [hR,hsnr]
  apply (div_le_iff₀ hD).2
  have hnum : 2*R ≤ h^2*P+R := by linarith only [hsnr]
  have hcoef : (1 / u : ℝ) = 2 * (1 / (2*u)) := by field_simp
  rw [hcoef]
  nlinarith only [mul_le_mul_of_nonneg_left hnum
    (show 0 ≤ (1 / (2*u)) * P by positivity)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
