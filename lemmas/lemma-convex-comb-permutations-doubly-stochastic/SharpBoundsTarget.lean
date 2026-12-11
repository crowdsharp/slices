/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_convex_comb_permutations_doubly_stochastic/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Convex Hull of Permutation Matrices Preserves Doubly Stochastic Row & Column Margins (`lemma-convex-comb-permutations-doubly-stochastic`): Proves the converse inclusion of Birkhoff–von Neumann: every convex combination of n × n permutation matrices is doubly stochastic. -/
def lemma_convex_comb_permutations_doubly_stochastic_spec : Prop :=
  ∀ (n K : ℕ) (w : Fin K → ℝ) (σ : Fin K → Equiv.Perm (Fin n)),
    (∀ r : Fin K, 0 ≤ w r) →
    (∑ r : Fin K, w r = 1) →
    (∀ i : Fin n, ∑ j : Fin n, (∑ r : Fin K, w r * (if σ r i = j then (1 : ℝ) else 0)) = 1) ∧
    (∀ j : Fin n, ∑ i : Fin n, (∑ r : Fin K, w r * (if σ r i = j then (1 : ℝ) else 0)) = 1)

private theorem permutationMargins {n K : ℕ} (w : Fin K → ℝ)
    (σ : Fin K → Equiv.Perm (Fin n)) (hw : ∑ r, w r = 1) :
    (∀ i : Fin n, ∑ j : Fin n, (∑ r : Fin K, w r * (if σ r i = j then (1 : ℝ) else 0)) = 1) ∧
    (∀ j : Fin n, ∑ i : Fin n, (∑ r : Fin K, w r * (if σ r i = j then (1 : ℝ) else 0)) = 1) := by
  constructor
  · intro i
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [hw, eq_comm]
  · intro j
    rw [Finset.sum_comm]
    have he (r : Fin K) (i : Fin n) : σ r i = j ↔ i = (σ r).symm j :=
      (σ r).eq_symm_apply.symm
    simp_rw [he, ← Finset.mul_sum]
    simp [hw]

theorem target_lemma : lemma_convex_comb_permutations_doubly_stochastic_spec := by
  intro n K w σ _ h
  exact permutationMargins w σ h

#print axioms target_lemma

end CrowdSharp.Lemmas
