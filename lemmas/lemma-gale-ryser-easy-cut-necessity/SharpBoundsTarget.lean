/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_gale_ryser_easy_cut_necessity/ -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Gale–Ryser Necessity: Any K Rows of a (0,1)-Matrix Sum to at Most ∑_{j=1}^n min(c_j, K) (`lemma-gale-ryser-easy-cut-necessity`): In each column j, summing M_{ij} ∈ {0, 1} over S ⊆ Fin m is bounded simultaneously by ∑_{i∈univ} M_{ij} = c_j and by |S| = K. -/
def lemma_gale_ryser_easy_cut_necessity_spec : Prop :=
  ∀ (m n : ℕ) (M : Fin m → Fin n → ℕ) (S : Finset (Fin m)),
    (∀ i : Fin m, ∀ j : Fin n, M i j = 0 ∨ M i j = 1) →
    (∑ i ∈ S, ∑ j : Fin n, M i j) ≤ ∑ j : Fin n, min (∑ i : Fin m, M i j) S.card

private theorem easy_cut (m n : ℕ) (M : Fin m → Fin n → ℕ) (S : Finset (Fin m))
    (hM : ∀ i j, M i j=0 ∨ M i j=1) :
    (∑ i ∈ S, ∑ j : Fin n, M i j) ≤ ∑ j : Fin n, min (∑ i : Fin m, M i j) S.card := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  apply le_min
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
  · calc
      _ ≤ ∑ _i ∈ S, (1:ℕ) := Finset.sum_le_sum (fun i _ => by rcases hM i j with h|h <;> simp [h])
      _ = _ := by simp

theorem target_lemma : lemma_gale_ryser_easy_cut_necessity_spec := easy_cut

#print axioms target_lemma

end CrowdSharp.Lemmas
