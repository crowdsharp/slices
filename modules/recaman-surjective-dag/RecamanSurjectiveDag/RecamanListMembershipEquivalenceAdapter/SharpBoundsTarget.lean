import RecamanSurjectiveDag.Specs

open scoped Classical

namespace RecamanSurjectiveDag.RecamanListMembershipEquivalenceAdapter

open RecamanSurjectiveDag.Specs

private theorem listStep (n : ℕ) : recamanList (n + 1) = recaman (n + 1) :: recamanList n := by
  simp only [recaman, recamanList]
  split <;> rfl

theorem recaman_list_mem_equiv_ok : RecamanSurjectiveDag.Specs.RecamanListMembershipEquivalenceAdapterSpec := by
  intro N m
  induction N with
  | zero => simp [recamanList, recaman, eq_comm]
  | succ N ih =>
    rw [listStep, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨k, hk, hm⟩)
      · exact ⟨N + 1, le_rfl, h.symm⟩
      · exact ⟨k, by omega, hm⟩
    · rintro ⟨k, hk, hm⟩
      by_cases he : k = N + 1
      · exact Or.inl (he ▸ hm).symm
      · exact Or.inr ⟨k, by omega, hm⟩

end RecamanSurjectiveDag.RecamanListMembershipEquivalenceAdapter
