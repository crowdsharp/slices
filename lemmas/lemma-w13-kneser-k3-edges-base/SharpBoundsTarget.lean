/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_kneser_k3_edges_base/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Kneser Graph KG(n, 3) Edge Count Base n=6 -/
noncomputable def lemma_w13_kneser_k3_edges_base_spec : Prop :=
  (((Nat.choose 6 3) : ℝ) * ((Nat.choose (6 - 3) 3) : ℝ) / 2) = (10 : ℝ)

theorem target_lemma : lemma_w13_kneser_k3_edges_base_spec := by
  unfold lemma_w13_kneser_k3_edges_base_spec
  rw [show Nat.choose 6 3 = 20 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  rw [show Nat.choose (6 - 3) 3 = 1 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
