/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_jordan_j6_p2/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CrowdSharp.Lemmas

/-- J_6(2) = 2^6 - 1 -/
noncomputable def lemma_w16_jordan_j6_p2_spec : Prop :=
  (2 : ℝ) ^ 6 * ∏ p ∈ (2 : ℕ).primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ 6)) = (2 : ℝ) ^ 6 - 1

theorem target_lemma : lemma_w16_jordan_j6_p2_spec := by
  have hp : (2 : ℕ).primeFactors = {2} := by decide +kernel
  norm_num [lemma_w16_jordan_j6_p2_spec, hp]

#print axioms target_lemma

end CrowdSharp.Lemmas
