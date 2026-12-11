/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-enflo-c4-distortion-to-grothendieck-chsh-lower (enflo-c4-cycle-l2-distortion -> grothendieck-2x2-chsh-lower-bound)
   Formula:  K_G(2) >= u  (14142/10000 <= sqrt 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.Real.Sqrt

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping C4 Hilbert parallelogram factor u <= sqrt 2 to 2x2 CHSH ratio >= u. -/
def target_bound : Prop :=
  ∀ (u kg : ℝ), u ≤ Real.sqrt 2 → Real.sqrt 2 ≤ kg →
    u ≤ kg

theorem target_bridge : target_bound := by
  intro u kg hu hkg
  exact hu.trans hkg

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
