/- CrowdSharp V8.2.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-bt-all-y-to-y50 (bt-shift-all-y -> bt-shift-y50)
   Formula:  C_{50} = \xi \qquad (\{y > 50\} \subset \{y > 1\})
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `bt-shift-all-y` to `bt-shift-y50`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), (∀ (x y : ℝ), 0 ≤ x → 1 < y → (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 2 * y / (Real.log y + u)) → (∀ (x y : ℝ), 0 ≤ x → 50 < y → (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) < 2 * y / (Real.log y + u))

theorem target_bridge : target_bound := by
  intro u h x y hx hy
  exact h x y hx (lt_trans (by norm_num) hy)

#print axioms target_bridge

end SharpBounds
