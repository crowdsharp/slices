import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Davies–Bourgain Bush Inequality (Pairwise Intersection ≤ 1 at Common Hub Forces |⋃ T_i| ≥ 1 + ∑ (|T_i| − 1)) (`lemma-bush-disjoint-tails-linear-union`): Proves the discrete bush packing identity: tubes intersecting pairwise only at a common hub x₀ have disjoint punctured arms T_i \ {x₀}, giving exact union size 1 + ∑ (|T_i| − 1). -/
def lemma_bush_disjoint_tails_linear_union_spec : Prop :=
  ∀ {α : Type} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m) (x0 : α) (T : Fin m → Finset α),
    (∀ i, x0 ∈ T i) →
    (∀ i j, i ≠ j → T i ∩ T j = {x0}) →
    (Finset.univ.biUnion T).card = 1 + ∑ i : Fin m, ((T i).card - 1)

theorem target_lemma : lemma_bush_disjoint_tails_linear_union_spec := by
  intro α _ m hm x0 T hmem hinter
  let tail (i : Fin m) := (T i).erase x0
  have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint tail := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have hint : x ∈ T i ∩ T j := Finset.mem_inter.mpr ⟨hi,(Finset.mem_erase.mp hj).2⟩
    rw [hinter i j hij] at hint
    exact hne (Finset.mem_singleton.mp hint)
  have hnot : x0 ∉ Finset.univ.biUnion tail := by
    simp [tail]
  have hunion : Finset.univ.biUnion T = insert x0 (Finset.univ.biUnion tail) := by
    ext x
    by_cases hx : x = x0
    · subst x
      have i : Fin m := ⟨0,by omega⟩
      have hh : x0 ∈ Finset.univ.biUnion T := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hmem i⟩
      simp [hh]
    · simp [tail,hx]
  rw [hunion, Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj]
  simp [tail,Finset.card_erase_of_mem,hmem,Nat.add_comm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
