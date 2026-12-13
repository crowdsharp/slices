import NewmanPartitionDag.Specs

namespace NewmanPartitionDag.MultipleModulusProjectionAdapter

theorem multiple_mod_newman_proj_ok : Specs.MultipleModulusProjectionAdapterSpec := by
  intro M K r N _ _ hr ⟨n, hn, hmod⟩
  refine ⟨n, hn, ?_⟩
  rw [← Nat.mod_mod_of_dvd (Fintype.card (Nat.Partition n)) (dvd_mul_right M K),
    hmod, Nat.mod_eq_of_lt hr]

#print axioms multiple_mod_newman_proj_ok
end NewmanPartitionDag.MultipleModulusProjectionAdapter
