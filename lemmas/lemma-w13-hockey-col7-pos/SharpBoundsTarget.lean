/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hockey_col7_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Hockey-Stick Col 7 Positivity -/
noncomputable def lemma_w13_hockey_col7_pos_spec : Prop :=
  ∀ n : ℕ, 7 ≤ n → 0 < ∑ k ∈ Finset.Icc 7 n, ((Nat.choose k 7) : ℝ)

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 7 n, ((Nat.choose k 7) : ℝ)) = ((Nat.choose (n + 1) 8) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 7
theorem target_lemma : lemma_w13_hockey_col7_pos_spec := by
  intro n hn
  rw [column_sum]
  exact_mod_cast (Nat.choose_pos (show 8 ≤ n + 1 by omega))

#print axioms target_lemma

end CrowdSharp.Lemmas
