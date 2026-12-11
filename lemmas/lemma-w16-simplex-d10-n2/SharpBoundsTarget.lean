/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_simplex_d10_n2/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- 10-Simplex n=2 = 11 -/
noncomputable def lemma_w16_simplex_d10_n2_spec : Prop :=
  ((Nat.choose 11 10) : ℝ) = 11

theorem target_lemma : lemma_w16_simplex_d10_n2_spec := by
  unfold lemma_w16_simplex_d10_n2_spec
  rw [show Nat.choose ((2 : ℕ) + 9) 10 = 11 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
