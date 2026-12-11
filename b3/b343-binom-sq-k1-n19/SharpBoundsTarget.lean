/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b343-binom-sq-k1-n19/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Weighted Squared Binomial Σ k^1 C(19, k)² -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (19 + 1), ((k : ℝ) ^ 1) * (((Nat.choose 19 k) : ℝ) ^ 2))

theorem target_bound : target_pred 335780006100 := by
  unfold target_pred
  have h : (∑ k ∈ Finset.range (19 + 1), k ^ 1 * (Nat.choose 19 k) ^ 2) = 335780006100 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide
  exact_mod_cast h.ge

#print axioms target_bound

end SharpBounds
