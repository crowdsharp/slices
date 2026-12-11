/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_kneser_k4_edges_next/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Kneser Graph KG(n, 4) Edge Count n=9 -/
noncomputable def lemma_w16_kneser_k4_edges_next_spec : Prop :=
  (((Nat.choose 9 4) : ℝ) * ((Nat.choose (9 - 4) 4) : ℝ) / 2) = (315 : ℝ)

theorem target_lemma : lemma_w16_kneser_k4_edges_next_spec := by
  unfold lemma_w16_kneser_k4_edges_next_spec
  rw [show Nat.choose 9 4 = 126 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  rw [show Nat.choose (9 - 4) 4 = 5 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
