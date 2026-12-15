/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-azuma-mgf-to-gaussian-tail (azuma-symmetric-mgf-exponent-const -> azuma-tail-gaussian-exponent-factor)
   Formula:  C_tail = 1 / (4 * u)  (1/2 -> 1/2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping CGF variance factor u to Fenchel tail factor 1 / (4u). -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 < u →
    ∀ (t V : ℝ), 0 < t → 0 < V →
      ∃ s : ℝ, 0 < s ∧
        Real.exp (-s * t + u * (s ^ 2) * V) ≤ Real.exp (-(1 / (4 * u)) * (t ^ 2) / V)

theorem target_bridge : target_bound := by
  intro u hu t V ht hV
  refine ⟨t / (2*u*V), by positivity, Real.exp_le_exp.mpr ?_⟩
  apply le_of_eq
  field_simp
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
