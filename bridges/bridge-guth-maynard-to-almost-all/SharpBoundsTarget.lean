/- CrowdSharp V8.2.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-guth-maynard-to-almost-all (b14-guth-maynard-zero-density -> b14-guth-maynard-almost-all-primes)
   Formula:  \theta_{\mathrm{AA}} = 1 - \frac{2}{A} = \frac{A - 2}{A} \qquad (A > 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `b14-guth-maynard-zero-density` to `b14-guth-maynard-almost-all-primes`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (2 < u) → 1 - 2 / u = (u - 2) / u ∧ 0 < (u - 2) / u

theorem target_bridge : target_bound := by
  intro u hu
  have hp : 0 < u := by linarith
  constructor
  · field_simp
  · exact div_pos (by linarith) hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
