/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_rm_dim_r2_ge_1/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- dim RM(2, m) ≥ 1 -/
noncomputable def lemma_w13_rm_dim_r2_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ (∑ i ∈ Finset.range (2 + 1), ((Nat.choose n i) : ℝ))

private theorem dimension_ge_one (n : ℕ) :
    (1 : ℝ) ≤ ∑ i ∈ Finset.range (2 + 1), (Nat.choose n i : ℝ) := by
  have h := Finset.single_le_sum (s := Finset.range (2 + 1))
    (f := fun i : ℕ => (Nat.choose n i : ℝ)) (a := 0)
    (fun i _ => by positivity) (by simp)
  simpa using h
theorem target_lemma : lemma_w13_rm_dim_r2_ge_1_spec := by
  exact dimension_ge_one

#print axioms target_lemma

end CrowdSharp.Lemmas
