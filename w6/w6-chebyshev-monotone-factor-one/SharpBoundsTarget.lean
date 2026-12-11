/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-chebyshev-monotone-factor-one/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Chebyshev Monotone Sum Correlation Constant (n ∑ a_i b_i ≥ C · (∑ a_i)(∑ b_i), Exact C = 1) (`w6-chebyshev-monotone-factor-one`):
    Exact sharp factor 1 in Chebyshev's monotone sum inequality (attained whenever a or b is constant). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (a b : Fin n → ℝ),
    Monotone a → Monotone b → (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
    C * ((∑ i : Fin n, a i) * (∑ j : Fin n, b j)) ≤ (n : ℝ) * (∑ i : Fin n, a i * b i)

theorem target_bound : target_pred 1 := by
  refine ⟨zero_lt_one, ?_⟩
  intro n a b ha hb _ _
  rw [one_mul]
  have h := (ha.monovary hb).monovaryOn (s := (Finset.univ : Finset (Fin n)))
  simpa only [Finset.card_univ, Fintype.card_fin] using h.sum_mul_sum_le_card_mul_sum

#print axioms target_bound

end SharpBounds
