/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_rm_dim_r6_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- dim RM(6,m) > 0 -/
noncomputable def lemma_w16_rm_dim_r6_pos_spec : Prop :=
  ∀ n : ℕ, 0 < (∑ i ∈ Finset.range (6 + 1), ((Nat.choose n i) : ℝ))

private theorem dimension_ge_one (n : ℕ) :
    (1 : ℝ) ≤ ∑ i ∈ Finset.range (6 + 1), (Nat.choose n i : ℝ) := by
  have h := Finset.single_le_sum (s := Finset.range (6 + 1))
    (f := fun i : ℕ => (Nat.choose n i : ℝ)) (a := 0)
    (fun i _ => by positivity) (by simp)
  simpa using h

theorem target_lemma : lemma_w16_rm_dim_r6_pos_spec := by
  intro n
  exact lt_of_lt_of_le (by norm_num) (dimension_ge_one n)

#print axioms target_lemma

end CrowdSharp.Lemmas
