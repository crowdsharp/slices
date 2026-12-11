/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-chebyshev-monotone-sum-inequality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-chebyshev-monotone-sum-inequality/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Chebyshev's Monotone Sum Inequality (n ∑ a_i b_i ≥ (∑ a_i)(∑ b_i) for Co-Monotone Sequences) (`summit-w6-chebyshev-monotone-sum-inequality`):
    Pafnuty Chebyshev's discrete correlation inequality for all n ∈ ℕ: whenever a and b are both nondecreasing on Fin n, n ∑ a_i b_i − (∑ a_i)(∑ b_i) = ½ ∑_{i,j} (a_i − a_j)(b_i − b_j) ≥ 0. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-chebyshev-monotone-sum-inequality/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b →
    (∑ i : Fin n, a i) * (∑ j : Fin n, b j) ≤ (n : ℝ) * (∑ i : Fin n, a i * b i)

theorem target_theorem : target_conjecture := by
  intro n a b ha hb
  have h := (ha.monovary hb).monovaryOn (s := (Finset.univ : Finset (Fin n)))
  simpa only [Finset.card_univ, Fintype.card_fin] using h.sum_mul_sum_le_card_mul_sum

#print axioms target_theorem

end SharpBounds.Summits
