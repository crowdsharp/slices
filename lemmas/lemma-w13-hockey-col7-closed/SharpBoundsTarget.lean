/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hockey_col7_closed/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Hockey-Stick Col 7 Closed Form -/
noncomputable def lemma_w13_hockey_col7_closed_spec : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∑ k ∈ Finset.Icc 7 n, ((Nat.choose k 7) : ℝ) = ((Nat.choose (n + 1) (7 + 1)) : ℝ)

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 7 n, ((Nat.choose k 7) : ℝ)) = ((Nat.choose (n + 1) 8) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 7
theorem target_lemma : lemma_w13_hockey_col7_closed_spec := by
  intro n _
  exact column_sum n

#print axioms target_lemma

end CrowdSharp.Lemmas
