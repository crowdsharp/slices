/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_ferrers_conjugate_min_column_identity/ -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Ferrers Conjugate Prefix Sum Identity (∑_{k=1}^K #{j : c_j ≥ k} = ∑_{j=1}^n min(c_j, K)) (`lemma-ferrers-conjugate-min-column-identity`): Swapping summation order over 1 ≤ k ≤ K and j ∈ Fin n identifies the prefix sum of the Ferrers conjugate c* with the truncated column sum ∑_j min(c_j, K). -/
def lemma_ferrers_conjugate_min_column_identity_spec : Prop :=
  ∀ (n K : ℕ) (c : Fin n → ℕ),
    (∑ k ∈ Finset.range K, (Finset.univ.filter (fun j : Fin n => k + 1 ≤ c j)).card) =
      ∑ j : Fin n, min (c j) K

theorem target_lemma : lemma_ferrers_conjugate_min_column_identity_spec := by
  intro n K c
  have he (t : ℕ) : ((Finset.range K).filter (fun k => k+1≤t)) = Finset.range (min t K) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
    omega
  calc
    _ = ∑ k ∈ Finset.range K, ∑ j : Fin n, if k+1≤c j then (1:ℕ) else 0 := by
      exact Finset.sum_congr rfl (fun k _ => (Finset.sum_boole (R:=ℕ) (fun j : Fin n => k+1≤c j) Finset.univ).symm)
    _ = ∑ j : Fin n, ∑ k ∈ Finset.range K, if k+1≤c j then (1:ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_boole (R:=ℕ) (fun k => k+1≤c j) (Finset.range K),he,Finset.card_range]
      rfl

#print axioms target_lemma

end CrowdSharp.Lemmas
