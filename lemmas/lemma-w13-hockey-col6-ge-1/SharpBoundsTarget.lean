/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hockey_col6_ge_1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Hockey-Stick Col 6 ≥ 1 -/
noncomputable def lemma_w13_hockey_col6_ge_1_spec : Prop :=
  ∀ n : ℕ, 6 ≤ n → 1 ≤ ∑ k ∈ Finset.Icc 6 n, ((Nat.choose k 6) : ℝ)

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 6 n, ((Nat.choose k 6) : ℝ)) = ((Nat.choose (n + 1) 7) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 6
theorem target_lemma : lemma_w13_hockey_col6_ge_1_spec := by
  intro n hn
  rw [column_sum]
  have hp := Nat.choose_pos (show 7 ≤ n + 1 by omega)
  exact_mod_cast (show 1 ≤ (n + 1).choose 7 by omega)

#print axioms target_lemma

end CrowdSharp.Lemmas
