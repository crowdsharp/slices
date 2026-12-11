/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_multinom4_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Bounds

namespace CrowdSharp.Lemmas

/-- 4-Multinomial Positivity -/
noncomputable def lemma_w13_multinom4_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ((Nat.factorial (4 * n)) : ℝ) / (((Nat.factorial n) : ℝ) ^ 4)

theorem target_lemma : lemma_w13_multinom4_pos_spec := by
  intro n
  positivity

#print axioms target_lemma

end CrowdSharp.Lemmas
