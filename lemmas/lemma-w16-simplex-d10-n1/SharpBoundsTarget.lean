/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_simplex_d10_n1/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- 10-Simplex n=1 = 1 -/
noncomputable def lemma_w16_simplex_d10_n1_spec : Prop :=
  ((Nat.choose 10 10) : ℝ) = 1

theorem target_lemma : lemma_w16_simplex_d10_n1_spec := by
  unfold lemma_w16_simplex_d10_n1_spec
  rw [show Nat.choose ((1 : ℕ) + 9) 10 = 1 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
