/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_doubly_stochastic_hall_condition/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Doubly Stochastic Support-Graph Hall Neighborhood Inequality (|N(S)| ≥ |S|) (`lemma-doubly-stochastic-hall-condition`): Summing M_{i,j} over i ∈ S and j ∈ N(S) captures full row sums |S| while being bounded above by column sums |N(S)|, proving Hall's marriage condition. -/
def lemma_doubly_stochastic_hall_condition_spec : Prop :=
  ∀ (n : ℕ) (M : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
    (∀ i j : Fin n, 0 ≤ M i j) →
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
    S.card ≤ (Finset.univ.filter (fun j : Fin n => ∃ i ∈ S, 0 < M i j)).card

theorem target_lemma : lemma_doubly_stochastic_hall_condition_spec := by
  classical
  intro n M S hM hRow hCol
  let T := Finset.univ.filter (fun j : Fin n => ∃ i ∈ S, 0 < M i j)
  have hRowT (i : Fin n) (hi : i ∈ S) : ∑ j ∈ T, M i j = 1 := by
    rw [← hRow i]
    apply Finset.sum_subset (Finset.subset_univ T)
    intro j _ hj
    exact le_antisymm (le_of_not_gt (fun hp =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hp⟩))) (hM i j)
  apply (Nat.cast_le (α := ℝ)).mp
  change (S.card : ℝ) ≤ (T.card : ℝ)
  calc
    (S.card : ℝ) = ∑ i ∈ S, ∑ j ∈ T, M i j := by
      rw [Finset.sum_congr rfl hRowT]
      simp
    _ = ∑ j ∈ T, ∑ i ∈ S, M i j := Finset.sum_comm
    _ ≤ ∑ j ∈ T, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← hCol j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hM i j)
    _ = _ := by simp

#print axioms target_lemma

end CrowdSharp.Lemmas
