/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_laplacian_quadratic_form/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Graph Laplacian Quadratic Form Identity: x^T L x = (1/2) ∑_{u~v} (x_u - x_v)² -/
noncomputable def lemma_laplacian_quadratic_form_spec : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (d : ℝ) * (∑ u : Fin n, (x u) ^ 2) -
      (∑ u : Fin n, ∑ v : Fin n, if adj u v = true then x u * x v else 0) =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if adj u v = true then (x u - x v) ^ 2 else 0

theorem target_lemma : lemma_laplacian_quadratic_form_spec := by
  intro n d adj x _ hsym hreg
  let A : Fin n → Fin n → ℝ := fun u v => if adj u v = true then 1 else 0
  have hrow (u : Fin n) : ∑ v, A u v = d := by simp only [A, Finset.sum_boole, hreg]
  have hcol (v : Fin n) : ∑ u, A u v = d := by simpa only [A, hsym v] using hrow v
  have hL (u v : Fin n) : (if adj u v = true then (x u - x v)^2 else 0) =
      x u^2 * A u v + x v^2 * A u v -
        2 * (if adj u v = true then x u*x v else 0) := by
    by_cases h : adj u v = true
    · simp [A, h]
      ring
    · simp [A, h]
  have h₁ : (∑ u : Fin n, ∑ v : Fin n, x u^2 * A u v) = (∑ u, x u^2) * d := by
    simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul]
  have h₂ : (∑ u : Fin n, ∑ v : Fin n, x v^2 * A u v) = (∑ u, x u^2) * d := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul]
  simp only [hL, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂]
  simp only [← Finset.mul_sum]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
