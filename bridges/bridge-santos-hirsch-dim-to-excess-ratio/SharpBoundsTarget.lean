/- CrowdSharp V8.92.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-santos-hirsch-dim-to-excess-ratio (santos-msw-non-hirsch-min-dimension -> santos-msw-hirsch-excess-ratio)
   Formula:  R = (u + 1) / u  (20 -> 21/20, 4 -> 5/4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked Mobius transfer bridge predicate proving (d + 1) / d >= (u + 1) / u whenever 0 < d <= u. -/
def target_bound : Prop :=
  ∀ (u d : ℝ), 0 < d → d ≤ u →
    (u + 1) / u ≤ (d + 1) / d

theorem target_bridge : target_bound := by
  intro u d hd hdu
  have hu := hd.trans_le hdu
  apply (div_le_div_iff₀ hu hd).2
  nlinarith only [hdu]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
