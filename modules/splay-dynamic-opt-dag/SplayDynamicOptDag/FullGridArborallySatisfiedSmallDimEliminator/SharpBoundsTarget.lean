import SplayDynamicOptDag.Specs

open scoped Classical

namespace SplayDynamicOptDag.FullGridArborallySatisfiedSmallDimEliminator


theorem full_grid_arboral_small_ok : SplayDynamicOptDag.Specs.FullGridArborallySatisfiedSmallDimEliminatorSpec := by
  have grid (n m : ℕ) : Specs.IsArborallySatisfied (Finset.univ : Finset (Fin n × Fin m)) := by
    intro p _ q _ hp hq
    refine ⟨(p.1, q.2), Finset.mem_univ _, ?_, ?_, min_le_left _ _, le_max_left _ _,
      min_le_right _ _, le_max_right _ _⟩
    · exact fun e => hq (congrArg Prod.snd e).symm
    · intro e
      have he := congrArg (fun z : Fin n × Fin m => z.1) e
      exact hp he
  refine ⟨grid, ?_⟩
  intro n m _ _ hsmall
  refine ⟨fun _ _ => Finset.univ, by intros; rfl, ?_⟩
  intro X
  have hfilter : (Finset.univ.filter (fun p : Fin n × Fin m =>
      X p.2 = p.1 ∨ p.1 ∈ (Finset.univ : Finset (Fin n)))) = Finset.univ := by simp
  dsimp
  rw [hfilter]
  refine ⟨grid n m, ?_⟩
  intro Y_off hY _
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rcases hsmall with hn | hm
  · have hcount := Finset.card_le_card_of_injOn (s := Finset.univ)
      (t := Y_off) (fun t : Fin m => (X t, t)) (fun t _ => hY t)
      (fun _ _ _ _ e => congrArg Prod.snd e)
    have hfloor : m ≤ Y_off.card := by simpa using hcount
    have hmul := Nat.mul_le_mul hn hfloor
    omega
  · have hmul := Nat.mul_le_mul_left n hm
    omega

end SplayDynamicOptDag.FullGridArborallySatisfiedSmallDimEliminator
