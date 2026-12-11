/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_balls_in_bins_markov_layer_fraction/ -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Total-Ball Conservation Occupancy Fraction Bound (∑_{b=1}^n load(b) = n ⟹ #{b : load(b) ≥ k} ≤ n / k) (`lemma-balls-in-bins-markov-layer-fraction`): Proves that in any placement of ≤ n balls into n bins, the fraction of bins holding ≥ 2 balls is deterministically at most 1/2, seeding the Power-of-Two-Choices double-exponential cascade without randomness. -/
def lemma_balls_in_bins_markov_layer_fraction_spec : Prop :=
  ∀ (n k : ℕ), 1 ≤ k →
    ∀ L : Fin n → ℕ, (∑ b : Fin n, L b) ≤ n →
      k * (Finset.univ.filter (fun b : Fin n => k ≤ L b)).card ≤ n

theorem target_lemma : lemma_balls_in_bins_markov_layer_fraction_spec := by
  intro n k _ ℓ h
  let S := Finset.univ.filter (fun b : Fin n => k ≤ ℓ b)
  change k*S.card ≤ n
  calc
    _ = ∑ b ∈ S, k := by simp [Nat.mul_comm]
    _ ≤ ∑ b ∈ S, ℓ b := Finset.sum_le_sum (fun b hb => (Finset.mem_filter.mp hb).2)
    _ ≤ ∑ b : Fin n, ℓ b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := h

#print axioms target_lemma

end CrowdSharp.Lemmas
