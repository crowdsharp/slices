/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-seymour-6flow-to-bridgeless-flow (seymour-2x3-product-flow-max-val -> jaeger-2x2x2-product-flow-max-val)
   Formula:  C_8flow = u + 2  (5 -> 7)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `seymour-2x3-product-flow-max-val` to `jaeger-2x2x2-product-flow-max-val`. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (a b : ℤ), |a| ≤ 1 → |b| ≤ 2 → (a ≠ 0 ∨ b ≠ 0) →
      (3 * a + b ≠ 0) ∧ (((|3 * a + b| : ℤ) : ℝ) ≤ u)) →
    (∀ (a b c : ℤ), |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (4 * a + 2 * b + c ≠ 0) ∧ (((|4 * a + 2 * b + c| : ℤ) : ℝ) ≤ u + 2))

theorem target_bridge : target_bound := by
  intro u h a b c ha hb hc hne
  have hu := (h 1 2 (by norm_num) (by norm_num) (Or.inl (by norm_num))).2
  norm_num at hu
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have hm : |4 * a + 2 * b + c| ≤ 7 := abs_le.mpr ⟨by omega, by omega⟩
  refine ⟨by omega, ?_⟩
  have hm' : (((|4 * a + 2 * b + c| : ℤ) : ℝ)) ≤ 7 := by exact_mod_cast hm
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
