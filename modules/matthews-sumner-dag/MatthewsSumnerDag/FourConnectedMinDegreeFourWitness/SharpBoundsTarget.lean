import MatthewsSumnerDag.Specs

namespace MatthewsSumnerDag.FourConnectedMinDegreeFourWitness
open Specs

theorem four_conn_mindeg4_ok : Specs.FourConnectedMinDegreeFourWitnessSpec := by
  classical
  intro n G h
  have hn : 5 ≤ n := h.1
  refine ⟨hn, fun v => ?_⟩
  let S := Finset.univ.filter fun u => G.Adj v u
  change 4 ≤ S.card
  by_contra! hs
  have hv : v ∉ S := fun hv => (G.ne_of_adj (Finset.mem_filter.mp hv).2) rfl
  have hcard : (insert v S).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem hv, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hnot : w ∉ S := fun hm => hw (Finset.mem_insert_of_mem hm)
  have hne : w ≠ v := fun he => hw (he ▸ Finset.mem_insert_self _ _)
  have no_path (a : Fin n)
      (p : Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ G.Adj a b) v a) : a = v := by
    induction p with
    | refl => rfl
    | @tail a b _ he ih =>
      subst a
      exact False.elim (he.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, he.2.2⟩))
  exact hne (no_path w (h.2 S hs v w hv hnot))

#print axioms four_conn_mindeg4_ok
end MatthewsSumnerDag.FourConnectedMinDegreeFourWitness
