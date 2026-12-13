/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-paxos-quorum-fraction-to-replication-slope (paxos-majority-quorum-fraction-floor -> paxos-crash-quorum-replication-slope)
   Formula:  C_repl = 1 / (-u + 1)  (1/2 -> 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping strict quorum fraction (n - f)/n > u to n / f > 1 / (1 - u). -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u → u < 1 →
    ∀ (n f : ℝ), 0 < n → 0 < f → u < (n - f) / n →
      1 / (-u + 1) < n / f

theorem target_bridge : target_bound := by
  intro u _ h1 n f hn hf h
  have hd : 0 < -u+1 := by linarith
  have h' := (lt_div_iff₀ hn).1 h
  apply (lt_div_iff₀ hf).2
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ hd).2
  nlinarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
