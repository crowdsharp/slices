/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_no_augmenting_path_saturated_cut/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Residually Closed (s, t)-Cut Saturates Min-Cut Capacity (val(f) = cap(S, S̅)) (`lemma-no-augmenting-path-saturated-cut`): Standalone Ford–Fulkerson residual saturation lemma certifying zero duality gap when no residual edge leaves S. -/
def lemma_no_augmenting_path_saturated_cut_spec : Prop :=
  ∀ (n : ℕ) (cap flow : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
    (∀ u v : Fin n, 0 ≤ flow u v ∧ flow u v ≤ cap u v) →
    (∀ u ∈ S, ∀ v : Fin n, (flow u v < cap u v ∨ 0 < flow v u) → v ∈ S) →
    (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) - (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v

private theorem saturated {n : ℕ} (cap flow : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (hf : ∀ u v, 0 ≤ flow u v ∧ flow u v ≤ cap u v)
    (hr : ∀ u ∈ S, ∀ v, (flow u v < cap u v ∨ 0 < flow v u) → v ∈ S) :
    (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) -
      (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v := by
  classical
  have forward : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    exact le_antisymm (hf u v).2 (le_of_not_gt fun h =>
      (Finset.mem_sdiff.mp hv).2 (hr u hu v (Or.inl h)))
  have backward : (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    exact le_antisymm (le_of_not_gt fun h =>
      (Finset.mem_sdiff.mp hu).2 (hr v hv u (Or.inr h))) (hf u v).1
  rw [forward, backward, sub_zero]

theorem target_lemma : lemma_no_augmenting_path_saturated_cut_spec := by
  intro n cap flow S hf hr
  exact saturated cap flow S hf hr

#print axioms target_lemma

end CrowdSharp.Lemmas
