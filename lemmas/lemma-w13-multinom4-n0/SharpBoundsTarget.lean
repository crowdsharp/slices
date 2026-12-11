/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_multinom4_n0/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Bounds

namespace CrowdSharp.Lemmas

/-- 4-Multinomial n=0 -/
noncomputable def lemma_w13_multinom4_n0_spec : Prop :=
  ((Nat.factorial 0) : ℝ) / (((Nat.factorial 0) : ℝ) ^ 4) = 1

theorem target_lemma : lemma_w13_multinom4_n0_spec := by
  norm_num [lemma_w13_multinom4_n0_spec, Nat.factorial]

#print axioms target_lemma

end CrowdSharp.Lemmas
