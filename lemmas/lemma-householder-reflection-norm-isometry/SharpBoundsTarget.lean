/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_householder_reflection_norm_isometry/ -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Householder Reflection Euclidean Norm Isometry (v ≠ 0 ⟹ ‖y − 2(⟨v,y⟩/‖v‖²) v‖₂² = ‖y‖₂²) (`lemma-householder-reflection-norm-isometry`): Proves that every nonzero Householder reflector H_v preserves Euclidean squared norms identically across ℝⁿ. -/
def lemma_householder_reflection_norm_isometry_spec : Prop :=
  ∀ (n : ℕ) (v y : Fin n → ℝ),
    (∑ i : Fin n, (v i) ^ 2) ≠ 0 →
    let c : ℝ := 2 * (∑ i : Fin n, v i * y i) / (∑ i : Fin n, (v i) ^ 2)
    (∑ i : Fin n, (y i - c * v i) ^ 2) = (∑ i : Fin n, (y i) ^ 2)

theorem target_lemma : lemma_householder_reflection_norm_isometry_spec := by
  intro n v y hv
  let A := ∑ i : Fin n, (v i)^2
  let B := ∑ i : Fin n, v i*y i
  let c : ℝ := 2*B/A
  change (∑ i : Fin n, (y i-c*v i)^2) = _
  have hc : c*A=2*B := by dsimp [c]; field_simp [show A≠0 from hv]
  calc
    _ = ∑ i : Fin n, ((y i)^2 - (2*c)*(v i*y i) + c^2*(v i)^2) := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ i : Fin n, (y i)^2) - (2*c)*B + c^2*A := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ = _ := by nlinarith only [congrArg (fun z : ℝ => c*z) hc]

#print axioms target_lemma

end CrowdSharp.Lemmas
