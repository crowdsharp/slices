/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_rm_dim_r2_mono/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- dim RM(2, m) Monotonicity -/
noncomputable def lemma_w13_rm_dim_r2_mono_spec : Prop :=
  ∀ n : ℕ, (∑ i ∈ Finset.range (2 + 1), ((Nat.choose n i) : ℝ)) ≤ ∑ i ∈ Finset.range (2 + 1), ((Nat.choose (n + 1) i) : ℝ)

theorem target_lemma : lemma_w13_rm_dim_r2_mono_spec := by
  intro n
  apply Finset.sum_le_sum
  intro i _
  exact_mod_cast Nat.choose_le_choose i (Nat.le_succ n)

#print axioms target_lemma

end CrowdSharp.Lemmas
