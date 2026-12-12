/- CrowdSharp V8.91.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-furedi-hajnal-to-stanley-wilf-catalan (furedi-hajnal-i2-linear-slope -> stanley-wilf-231-catalan-growth-base)
   Formula:  C_SW = 2 * u  (2 -> 4)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping Furedi-Hajnal I2 slope u >= 2 to Catalan growth base 2u >= 4. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 2 ≤ u →
    ∀ (n : ℕ), (Nat.choose (2 * n) n : ℝ) ≤ (2 * u) ^ n

theorem target_bridge : target_bound := by
  intro u hu n
  have hn : Nat.choose (2 * n) n ≤ 4 ^ n := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    exact Nat.choose_le_two_pow (2 * n) n
  calc
    _ ≤ (4 : ℝ) ^ n := by exact_mod_cast hn
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hu]) n

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
