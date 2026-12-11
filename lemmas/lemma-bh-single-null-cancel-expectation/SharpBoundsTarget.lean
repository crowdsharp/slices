/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bh_single_null_cancel_expectation/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Single-Null Cancellation Identity ((1 / k₀) · (k₀ · α / m) = α / m for All k₀ ≥ 1) (`lemma-bh-single-null-cancel-expectation`): Proves the exact algebraic cancellation that makes Benjamini–Hochberg invariant to arbitrary non-null p-values: whatever rejection count k₀ ≥ 1 the other m − 1 p-values induce when P_i = 0, dividing uniform cutoff probability (k₀/m)α by k₀ yields α/m identically! -/
def lemma_bh_single_null_cancel_expectation_spec : Prop :=
  ∀ (m k0 : ℕ) (α : ℝ), 1 ≤ m → 1 ≤ k0 →
    (1 / (k0 : ℝ)) * (((k0 : ℝ) / (m : ℝ)) * α) = α / (m : ℝ)

theorem target_lemma : lemma_bh_single_null_cancel_expectation_spec := by
  intro m k α hm hk
  have hh : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp [hh]

#print axioms target_lemma

end CrowdSharp.Lemmas
