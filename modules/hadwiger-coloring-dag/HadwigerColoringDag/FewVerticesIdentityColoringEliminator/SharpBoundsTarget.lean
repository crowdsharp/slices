import HadwigerColoringDag.Specs

namespace HadwigerColoringDag.FewVerticesIdentityColoringEliminator

open Specs

theorem few_vertices_hadwiger_ok : FewVerticesIdentityColoringEliminatorSpec := by
  intro t n adj _ hsize hloop
  refine ⟨Fin.castLE hsize, fun u v hadj he => ?_⟩
  have huv := Fin.castLE_injective hsize he
  subst v
  simp [hloop u] at hadj

#print axioms few_vertices_hadwiger_ok

end HadwigerColoringDag.FewVerticesIdentityColoringEliminator
