import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Gale–Shapley n² − n + 1 Worst-Case Proposal Termination Counting Lemma (`lemma-gale-shapley-proposal-pigeonhole`): If at most one proposer makes all n proposals while the other n − 1 proposers make at most n − 1 proposals each, total proposals cannot exceed n² − n + 1. -/
def lemma_gale_shapley_proposal_pigeonhole_spec : Prop :=
  ∀ (n : ℕ) (props : Fin n → ℕ) (i_last : Fin n),
    1 ≤ n →
    props i_last ≤ n →
    (∀ i : Fin n, i ≠ i_last → props i ≤ n - 1) →
    (∑ i : Fin n, props i) ≤ n * (n - 1) + 1

private theorem proposals {n : ℕ} (p : Fin n → ℕ) (j : Fin n) (hn : 1≤n) (hj : p j≤n)
    (h : ∀ i,i≠j → p i≤n-1) : ∑ i,p i ≤ n*(n-1)+1 := by
  have hh (i : Fin n) : p i ≤ (n-1)+(if i=j then 1 else 0) := by
    by_cases he : i=j
    · subst i; simp; omega
    · simpa [he] using h i he
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)

theorem target_lemma : lemma_gale_shapley_proposal_pigeonhole_spec := by
  intro n p j hn hj h
  exact proposals p j hn hj h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
