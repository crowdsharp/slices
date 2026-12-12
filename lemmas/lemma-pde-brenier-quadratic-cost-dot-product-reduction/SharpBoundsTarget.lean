/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-brenier-quadratic-cost-dot-product-reduction`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-brenier-quadratic-cost-dot-product-reduction/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/- @donor: quadratic-transport-swap-gap | The crossed minus uncrossed quadratic cost is twice the dot product of the two displacements. -/
section CrowdSharpDonor

theorem quadratic_swap_gap {ι : Type*} (s : Finset ι) (x xp y yp : ι → ℝ) :
    (∑ a ∈ s, ((x a-yp a)^2 + (xp a-y a)^2)) -
        (∑ a ∈ s, ((x a-y a)^2 + (xp a-yp a)^2)) =
      2 * (∑ a ∈ s, (xp a-x a) * (yp a-y a)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

example (x xp y yp : ℝ) :
    ((x-yp)^2 + (xp-y)^2) - ((x-y)^2 + (xp-yp)^2) =
      2 * ((xp-x) * (yp-y)) := by
  simpa using quadratic_swap_gap ({()} : Finset Unit) (fun _ => x) (fun _ => xp)
    (fun _ => y) (fun _ => yp)

end CrowdSharpDonor
/- @end_donor -/

/-!
# Quadratic Transport Cost Expansion (|x − y|² + |x' − y'|² ≤ |x − y'|² + |x' − y|² ⇔ ⟨x' − x, y' − y⟩ ≥ 0 Monotonicity!)
CrowdSharp Stage 0 structural lemma `lemma-pde-brenier-quadratic-cost-dot-product-reduction` feeding `summit-brenier-optimal-transport`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-brenier-quadratic-cost-dot-product-reduction`. -/
def lemma_statement : Prop :=
  ∀ x xp y yp : ℝ, ((x - y) ^ 2 + (xp - yp) ^ 2 ≤ (x - yp) ^ 2 + (xp - y) ^ 2) ↔ 0 ≤ (xp - x) * (yp - y)

theorem target_lemma : lemma_statement := by
  intro x xp y yp
  rw [← sub_nonneg]
  have h : (x - yp)^2 + (xp - y)^2 - ((x-y)^2 + (xp-yp)^2) =
      2 * ((xp - x) * (yp - y)) := by ring
  constructor <;> intro hh <;> linarith only [h,hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
