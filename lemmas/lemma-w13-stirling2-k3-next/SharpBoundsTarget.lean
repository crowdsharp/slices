/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_stirling2_k3_next/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- S(4, 3) = C(4, 2) -/
noncomputable def lemma_w13_stirling2_k3_next_spec : Prop :=
  (1 : ℝ) / ((Nat.factorial 3) : ℝ) * ∑ j ∈ Finset.range (3 + 1), ((-1 : ℝ) ^ (3 - j)) * ((Nat.choose 3 j) : ℝ) * ((j : ℝ) ^ 4) = ((Nat.choose (3+1) 2) : ℝ)

theorem target_lemma : lemma_w13_stirling2_k3_next_spec := by
  unfold lemma_w13_stirling2_k3_next_spec
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

#print axioms target_lemma

end CrowdSharp.Lemmas
