import DanzerConvexPiercingDag.Specs

open scoped Classical

namespace DanzerConvexPiercingDag.CentrallySymmetricOriginConvexLatticeWitness


theorem origin_symm_convex_pierce_ok : DanzerConvexPiercingDag.Specs.CentrallySymmetricOriginConvexLatticeWitnessSpec := by
  intro K hne hconv hsym
  obtain ⟨p, hp⟩ := hne
  have hneg : -p ∈ K := hsym p hp
  have hmid : midpoint ℝ p (-p) ∈ K := hconv.midpoint_mem hp hneg
  have he : midpoint ℝ p (-p) = 0 := by
    simp [midpoint_eq_smul_add]
  rw [he] at hmid
  exact ⟨0, ⟨0, 0, by simp, by simp⟩, hmid⟩

end DanzerConvexPiercingDag.CentrallySymmetricOriginConvexLatticeWitness
