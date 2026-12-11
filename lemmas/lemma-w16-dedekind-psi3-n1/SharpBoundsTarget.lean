/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_dedekind_psi3_n1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace CrowdSharp.Lemmas

/-- ψ_3(1) = 1 -/
noncomputable def lemma_w16_dedekind_psi3_n1_spec : Prop :=
  (1 : ℝ) ^ 3 * ∏ p ∈ (1 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 3)) = 1

theorem target_lemma : lemma_w16_dedekind_psi3_n1_spec := by
  norm_num [lemma_w16_dedekind_psi3_n1_spec]

#print axioms target_lemma

end CrowdSharp.Lemmas
