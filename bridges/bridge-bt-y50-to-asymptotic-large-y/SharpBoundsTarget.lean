/- CrowdSharp V8.91.2 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-bt-y50-to-asymptotic-large-y (bt-shift-y50 -> bt-shift-asymptotic-large-y)
   Formula:  C_inf = u  (Y_0 = 51 domain inclusion: {y >= 51} subset {y > 50})
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate embedding all-(y > 50) Brun-Titchmarsh shift u into y >= Y_0 via Y_0 = 51. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (x y : ℝ), 0 ≤ x → 50 < y →
      ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) <
        2 * y / (Real.log y + u)) →
    (∃ Y₀ : ℝ, 50 < Y₀ ∧
      ∀ (x y : ℝ), 0 ≤ x → Y₀ ≤ y →
        ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) <
          2 * y / (Real.log y + u))

theorem target_bridge : target_bound := by
  intro u h
  refine ⟨51, by norm_num, ?_⟩
  intro x y hx hy
  exact h x y hx (lt_of_lt_of_le (by norm_num) hy)

#print axioms target_bridge

end SharpBounds
