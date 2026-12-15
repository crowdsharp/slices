import SubmodularGreedyDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SubmodularGreedyDag.SubmodularStepMarginalDeficitWitness


theorem submodular_step_deficit_ok : SubmodularGreedyDag.Specs.SubmodularStepMarginalDeficitWitnessSpec := by
  classical
  intro n k f A A' T _ hk hmono hsub hgreedy
  let δ := f A' - f A
  have hδ : 0 ≤ δ := by
    apply sub_nonneg.mpr
    by_cases hA : A.Nonempty
    · obtain ⟨e, he⟩ := hA
      simpa only [Finset.insert_eq_of_mem he] using hgreedy e
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      exact hmono ∅ A' (Finset.empty_subset _)
  have aggregate (S : Finset (Fin n)) : f (A ∪ S) - f A ≤ (S.card : ℝ) * δ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S he ih =>
      have hunion : A ∪ insert e S = insert e (A ∪ S) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, or_left_comm]
      have hstep : f (insert e (A ∪ S)) - f (A ∪ S) ≤ δ := by
        by_cases hin : e ∈ A ∪ S
        · rw [Finset.insert_eq_of_mem hin, sub_self]
          exact hδ
        · exact (hsub A (A ∪ S) e hin Finset.subset_union_left).trans
            (sub_le_sub_right (hgreedy e) _)
      rw [hunion, Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      linarith only [ih, hstep]
  have hcard : (T.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact (sub_le_sub_right (hmono T (A ∪ T) Finset.subset_union_right) _).trans
    ((aggregate T).trans (mul_le_mul_of_nonneg_right hcard hδ))

end SubmodularGreedyDag.SubmodularStepMarginalDeficitWitness
