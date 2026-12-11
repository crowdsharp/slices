import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Ruzsa Difference-Set Triangle Inequality Prefactor (|V| · |U − W| ≤ C · |U − V| · |V − W|, C = 1) (`ruzsa-difference-triangle-factor`):
    Exact sharp constant C = 1 in Ruzsa's Difference Triangle Inequality. -/
def RuzsaDifferenceTriangleFactorBound (C : ℝ) : Prop :=
  ∀ (U V W : Finset ℤ),
    U.Nonempty → V.Nonempty → W.Nonempty →
    let sub := fun X Y : Finset ℤ => (X.product Y).image (fun p => p.1 - p.2)
    ((V.card * (sub U W).card : ℕ) : ℝ) ≤ C * (((sub U V).card * (sub V W).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
open scoped Pointwise in
theorem target_bound : RuzsaDifferenceTriangleFactorBound (1) := by
  intro U V W _ _ _
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub U V W
  have hc : (W-V).card = (V-W).card := by
    rw [← Finset.card_neg (W-V), sub_eq_add_neg, neg_add_rev, neg_neg, ← sub_eq_add_neg]
  rw [hc, Nat.mul_comm (U-W).card] at h
  dsimp only
  rw [one_mul]
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound
