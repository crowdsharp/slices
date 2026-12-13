import GaleShapleyPermDag.Specs

open scoped Classical

namespace GaleShapleyPermDag.SmallMarketUpToOnePermEliminator


theorem small_market_perm_ok : GaleShapleyPermDag.Specs.SmallMarketUpToOnePermEliminatorSpec := by
  intro n P R hn
  refine ⟨Equiv.refl _, ?_⟩
  rintro ⟨u, v, h, _⟩
  have huv : v = u := by
    apply Fin.ext
    have hv := v.isLt
    have hu := u.isLt
    omega
  subst v
  exact (lt_irrefl _) h

end GaleShapleyPermDag.SmallMarketUpToOnePermEliminator
