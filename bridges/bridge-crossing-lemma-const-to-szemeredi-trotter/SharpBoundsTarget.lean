/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-crossing-lemma-const-to-szemeredi-trotter (crossing-lemma-probabilistic-constant -> szemeredi-trotter-explicit-constant)
   Formula:  CrossingLemmaConst(u) → SzemerediTrotterConst(1 / (16 * u))
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Locked reciprocal Mobius transfer bridge mapping 1/64 -> 4. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (1 : ℝ) / 64 ≤ u → 1 / (16 * u) ≤ 4

theorem target_bridge : target_bound := by
  intro u hu
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu
  apply (div_le_iff₀ (by positivity : 0 < 16 * u)).2
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
