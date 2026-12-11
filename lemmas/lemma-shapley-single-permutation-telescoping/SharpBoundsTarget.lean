/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_shapley_single_permutation_telescoping/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Shapley Single-Permutation Marginal Telescoping Identity (∑_{i=1}^n (v(P_i^π ∪ {i}) − v(P_i^π)) = v([n]) − v(∅)) (`lemma-shapley-single-permutation-telescoping`): Reindexing the sum over i ∈ Fin n by arrival rank k = π(i) ∈ Fin n telescopes v(S_{k+1}) − v(S_k) directly to v(univ) − v(∅) for every single permutation π! -/
def lemma_shapley_single_permutation_telescoping_spec : Prop :=
  ∀ (n : ℕ) (v : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)),
    (∑ i : Fin n,
      let pre := Finset.univ.filter (fun j : Fin n => π j < π i)
      v (insert i pre) - v pre) = v Finset.univ - v ∅

private theorem sum_steps (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k+1)-f k))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring
theorem target_lemma : lemma_shapley_single_permutation_telescoping_spec := by
  intro n v π
  let A (k : ℕ) := Finset.univ.filter (fun j : Fin n => (π j).val<k)
  have he (i : Fin n) : insert i (A (π i).val) = A ((π i).val+1) := by
    ext j
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro (rfl|h) <;> omega
    · intro h
      rcases lt_or_eq_of_le (show (π j).val ≤ (π i).val by omega) with h|h
      · exact Or.inr h
      · exact Or.inl (π.injective (Fin.ext h))
  have h₀ : A 0=∅ := by ext j; simp [A]
  have hₙ : A n=Finset.univ := by ext j; simp [A]
  change (∑ i : Fin n, (v (insert i (A (π i).val))-v (A (π i).val))) = _
  simp_rw [he]
  calc
    _ = ∑ k : Fin n, (v (A (k.val+1))-v (A k.val)) := by
      exact Fintype.sum_equiv π _ _ (fun _ => rfl)
    _ = ∑ k ∈ Finset.range n, (v (A (k+1))-v (A k)) := Fin.sum_univ_eq_sum_range (fun k=>v (A (k+1))-v (A k)) n
    _ = _ := by rw [sum_steps (fun k=>v (A k)) n,hₙ,h₀]

#print axioms target_lemma

end CrowdSharp.Lemmas
