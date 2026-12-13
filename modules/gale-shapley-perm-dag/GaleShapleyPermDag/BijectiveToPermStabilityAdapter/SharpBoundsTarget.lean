import GaleShapleyPermDag.Specs

namespace GaleShapleyPermDag.BijectiveToPermStabilityAdapter

theorem bij_to_perm_stable_ok : Specs.BijectiveToPermStabilityAdapterSpec := by
  intro n p r f hf hs
  let μ := Equiv.ofBijective f hf
  refine ⟨μ, ?_⟩
  rintro ⟨i, j, hp, hr⟩
  exact hs ⟨i, j, μ.symm j, μ.apply_symm_apply j, hp, hr⟩

#print axioms bij_to_perm_stable_ok
end GaleShapleyPermDag.BijectiveToPermStabilityAdapter
