/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_v19_fact_zero/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace CrowdSharp.Lemmas

/-- v_19(0!) = 0 -/
noncomputable def lemma_w13_v19_fact_zero_spec : Prop :=
  padicValNat 19 (Nat.factorial 0) = 0

theorem target_lemma : lemma_w13_v19_fact_zero_spec := by
  change (Nat.maxPowDvdDiv 19 1).1 = 0
  rw [Nat.maxPowDvdDiv_one_right]

#print axioms target_lemma

end CrowdSharp.Lemmas
