/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-weierstrass-product-inequality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-weierstrass-product-inequality/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Weierstrass Product Inequality (∏_{i=1}^n (1 + aᵢ) ≥ 1 + ∑_{i=1}^n aᵢ for All aᵢ ≥ 0) (`summit-w7-weierstrass-product-inequality`):
    Classical multi-variable generalization of Bernoulli's inequality: for any nonnegative real numbers a₁, ..., a_n ≥ 0, ∏ (1 + aᵢ) ≥ 1 + ∑ aᵢ. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-weierstrass-product-inequality/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k) →
    1 + (Finset.range n).sum a ≤ (Finset.range n).prod (fun k => 1 + a k)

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

theorem target_theorem : target_conjecture  := by
  exact product_one_add_ge

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
