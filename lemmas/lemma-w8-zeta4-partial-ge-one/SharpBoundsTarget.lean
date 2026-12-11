/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_zeta4_partial_ge_one/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Zeta(4) Partial Sum Lower Bound ≥ 1. -/
noncomputable def lemma_w8_zeta4_partial_ge_one_spec : Prop :=
  ∀ N : ℕ, 1 ≤ N → (1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 4)

theorem target_lemma : lemma_w8_zeta4_partial_ge_one_spec := by
  intro N hN
  have h := Finset.single_le_sum
    (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4)
    (fun i _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  norm_num at h
  simpa only [one_div] using h

#print axioms target_lemma

end CrowdSharp.Lemmas
