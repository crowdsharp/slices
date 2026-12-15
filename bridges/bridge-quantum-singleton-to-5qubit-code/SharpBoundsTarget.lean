/- CrowdSharp V8.90.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-quantum-singleton-to-5qubit-code (quantum-singleton-redundancy-factor -> perfect-1error-quantum-code-min-qubits)
   Formula:  n_min = 2 * u + 1  (2 -> 5)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping Quantum Singleton slope u to k=1, d=3 minimum physical qubits 2u + 1. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (n k d : ℝ), 1 ≤ k → 1 ≤ d → u * (d - 1) ≤ n - k) →
    ∀ (n : ℝ), (u * ((3 : ℝ) - 1) ≤ n - 1) → 2 * u + 1 ≤ n

theorem target_bridge : target_bound := by
  intro u _ n h
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
