import CollatzDynamicsDag.Specs

open CollatzDynamicsDag.Specs

namespace CollatzDynamicsDag.StrongDescentReductionGate

theorem strong_descent_reduction_ok : StrongDescentReductionGateSpec := by
  intro hdesc n hn
  change ReachesOne n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      exact ⟨0, rfl⟩
    obtain ⟨k, _, hpos, hlt⟩ := hdesc n (by omega)
    obtain ⟨j, hj⟩ := ih _ hlt hpos
    refine ⟨j + k, ?_⟩
    change Nat.iterate collatzStep (j + k) n = 1
    rw [Function.iterate_add_apply]
    exact hj

#print axioms strong_descent_reduction_ok

end CollatzDynamicsDag.StrongDescentReductionGate
