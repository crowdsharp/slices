/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_lah_k4_next/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- L(5,4) -/
noncomputable def lemma_w16_lah_k4_next_spec : Prop :=
  ((Nat.choose 4 (4 - 1)) : ℝ) * ((Nat.factorial (4 + 1)) : ℝ) / ((Nat.factorial 4) : ℝ) = (4 * (4 + 1) : ℝ)

theorem target_lemma : lemma_w16_lah_k4_next_spec := by
  unfold lemma_w16_lah_k4_next_spec
  rw [show Nat.choose 4 (4 - 1) = 4 from by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl]
  norm_num [Nat.factorial]

#print axioms target_lemma

end CrowdSharp.Lemmas
