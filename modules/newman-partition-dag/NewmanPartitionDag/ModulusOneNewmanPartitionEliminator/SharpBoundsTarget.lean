import NewmanPartitionDag.Specs

namespace NewmanPartitionDag.ModulusOneNewmanPartitionEliminator

theorem mod1_newman_partition_ok : Specs.ModulusOneNewmanPartitionEliminatorSpec := by
  intro r N hr
  refine ⟨N, le_rfl, ?_⟩
  rw [Nat.mod_one]
  omega

#print axioms mod1_newman_partition_ok
end NewmanPartitionDag.ModulusOneNewmanPartitionEliminator
