import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Shannon Counting Lower Bound on Fan-In-2 Boolean Circuits (∃ f : {0,1}^m → {0,1} Requiring > 2^m / (4m) Gates) (`lemma-shannon-boolean-function-counting-bound`): By pigeonhole/injection, if a coding domain of size N < 2^{2^m} maps to Boolean truth tables (Fin m → Bool) → Bool (cardinality 2^{2^m}), there exists a Boolean function outside the range! -/
def lemma_shannon_boolean_function_counting_bound_spec : Prop :=
  ∀ (m N : ℕ) (eval_ckt : Fin N → ((Fin m → Bool) → Bool)),
    N < 2 ^ (2 ^ m) →
    ∃ f : (Fin m → Bool) → Bool, ∀ c : Fin N, eval_ckt c ≠ f

theorem target_lemma : lemma_shannon_boolean_function_counting_bound_spec := by
  intro m N g hn
  by_contra! h
  have card := Fintype.card_le_of_surjective g h
  simp [Fintype.card_pi] at card
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
