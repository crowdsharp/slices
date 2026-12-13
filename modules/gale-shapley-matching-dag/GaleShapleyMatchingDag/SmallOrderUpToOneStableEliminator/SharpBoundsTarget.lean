import GaleShapleyMatchingDag.Specs

open scoped Classical

namespace GaleShapleyMatchingDag.SmallOrderUpToOneStableEliminator


theorem small_order_stable_matching_ok : GaleShapleyMatchingDag.Specs.SmallOrderUpToOneStableEliminatorSpec := by
  intro n P R hn
  refine ⟨id, Function.bijective_id, ?_⟩
  rintro ⟨u, v, u', _, h, _⟩
  have huv : v = u := by
    apply Fin.ext
    have hv := v.isLt
    have hu := u.isLt
    omega
  rw [huv] at h
  exact (lt_irrefl _) h

end GaleShapleyMatchingDag.SmallOrderUpToOneStableEliminator
