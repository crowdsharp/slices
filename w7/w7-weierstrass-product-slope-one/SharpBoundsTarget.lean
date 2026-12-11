/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-weierstrass-product-slope-one/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Linear Coefficient in Weierstrass's Product Inequality (∏(1 + aᵢ) ≥ 1 + C ∑ aᵢ, Exact C = 1) (`w7-weierstrass-product-slope-one`):
    Exact optimal linear coefficient C = 1 (tight for n = 1 or small aᵢ → 0⁺). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 1 ∧ ∀ (n : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k) →
    1 + C * (Finset.range n).sum a ≤ (Finset.range n).prod (fun k => 1 + a k)

private theorem product_one_add_ge (n : ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    1 + (Finset.range n).sum a ≤ (Finset.range n).prod (fun k => 1 + a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hn : 0 ≤ (Finset.range n).sum a := Finset.sum_nonneg (fun k _ => ha k)
    calc
      _ ≤ (1 + (Finset.range n).sum a) * (1 + a n) := by
        nlinarith only [mul_nonneg hn (ha n)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith only [ha n])

theorem target_bound : target_pred 1 := by
  refine ⟨le_rfl, fun n a ha => ?_⟩
  simpa only [one_mul] using product_one_add_ge n a ha

end SharpBounds

#print axioms SharpBounds.target_bound
