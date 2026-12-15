import ReservoirSamplingDag.Specs

open ReservoirSamplingDag.Specs

namespace ReservoirSamplingDag.InsertedPredecessorCountWitness

theorem inserted_predecessor_count_ok : InsertedPredecessorCountWitnessSpec := by
  classical
  intro t k hk _ Snext hcard hlast
  let old := Snext.erase (Fin.last t)
  let outside := Finset.univ \ Snext
  let predecessors := Finset.univ.filter (fun Sprev : Finset (Fin (t + 1)) =>
    Sprev.card = k ∧ Fin.last t ∉ Sprev ∧ (Sprev ∩ Snext).card = k - 1)
  change predecessors.card = t + 1 - k
  have hold : old.card = k - 1 := by
    rw [Finset.card_erase_of_mem hlast, hcard]
  have hsub : old ⊆ Snext := Finset.erase_subset _ _
  have hinsert : ∀ x ∈ outside, insert x old \ Snext = {x} := by
    intro x hx
    have hx' := (Finset.mem_sdiff.mp hx).2
    rw [Finset.insert_sdiff_of_notMem old hx', Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    simp
  have hcards : outside.card = predecessors.card := by
    refine Finset.card_bij (fun x _ => insert x old) ?_ ?_ ?_
    · intro x hx
      have hx' := (Finset.mem_sdiff.mp hx).2
      have hxn : x ∉ old := fun h => hx' (hsub h)
      have hxlast : Fin.last t ≠ x := fun h => hx' (h ▸ hlast)
      have hi : insert x old ∩ Snext = old := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hy, hs⟩ => hy.elim (fun eq => (hx' (eq ▸ hs)).elim) id,
          fun hy => ⟨Or.inr hy, hsub hy⟩⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxn, hold]
        omega
      · simp [old, hxlast]
      · rw [hi, hold]
    · intro x hx y hy heq
      have h := congrArg (fun S => S \ Snext) heq
      rw [hinsert x hx, hinsert y hy] at h
      exact Finset.singleton_inj.mp h
    · intro S hS
      obtain ⟨_, hScard, hSlast, hIcard⟩ := Finset.mem_filter.mp hS
      have hI : S ∩ Snext = old := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨hxS, hxn⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_erase.mpr ⟨fun h => hSlast (h ▸ hxS), hxn⟩
        · rw [hold, hIcard]
      have hdiff : (S \ Snext).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_comm, hIcard, hScard]
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
      have hx' : x ∈ S \ Snext := by rw [hx]; simp
      refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx').2⟩, ?_⟩
      calc
        insert x old = S \ Snext ∪ (S ∩ Snext) := by rw [hx, hI, Finset.singleton_union]
        _ = S := Finset.sdiff_union_inter _ _
  rw [← hcards]
  change (Finset.univ \ Snext).card = _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]

#print axioms inserted_predecessor_count_ok

end ReservoirSamplingDag.InsertedPredecessorCountWitness
