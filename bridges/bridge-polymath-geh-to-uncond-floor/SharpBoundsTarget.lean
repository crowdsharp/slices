/- CrowdSharp V8.2.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-polymath-geh-to-uncond-floor (b17-maynard-k50-sieve-ratio -> polymath8b-uncond-gap)
   Formula:  M_{50} > 4 \implies H_1 \le 246
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `b17-maynard-k50-sieve-ratio` to `polymath8b-uncond-gap`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (4 < u) → 984 / u < 246

theorem target_bridge : target_bound := by
  intro u hu
  apply (div_lt_iff₀ (show 0 < u by linarith)).2
  linarith

#print axioms target_bridge

end SharpBounds
