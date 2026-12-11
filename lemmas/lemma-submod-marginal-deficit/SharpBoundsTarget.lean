import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Monotone Submodular Marginal-Gain Deficit Inequality (`lemma-submod-marginal-deficit`): Standalone submodular telescope lemma bounding f(T) − f(S) by the sum of singleton marginal gains over T \ S. -/
def lemma_submod_marginal_deficit_spec : Prop :=
  ∀ (n : ℕ) (f : Finset (Fin n) → ℝ),
    (∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B) →
    (∀ (A B : Finset (Fin n)) (e : Fin n), e ∉ B → A ⊆ B → f (insert e B) - f B ≤ f (insert e A) - f A) →
    ∀ S T : Finset (Fin n), f T - f S ≤ ∑ e ∈ T \ S, (f (insert e S) - f S)

theorem target_lemma : lemma_submod_marginal_deficit_spec := by
  intro n f mono sub S T
  classical
  have grow (U : Finset (Fin n)) : f (S ∪ U) - f S ≤ ∑ e ∈ U \ S,(f (insert e S)-f S) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert e U he ih =>
      by_cases hs : e ∈ S
      · simpa [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left U hs),Finset.insert_sdiff_of_mem U hs] using ih
      · have hm := sub S (S ∪ U) e (by simp [hs,he]) Finset.subset_union_left
        rw [Finset.union_insert,Finset.insert_sdiff_of_notMem _ hs,Finset.sum_insert (by simp [he])]
        linarith
  exact (sub_le_sub_right (mono T (S∪T) Finset.subset_union_right) _).trans (grow T)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
