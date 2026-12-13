import BollobasEldridgePackDag.Specs

namespace BollobasEldridgePackDag.InversePermPackingSymmetryAdapter

theorem inv_perm_pack_sym_ok : Specs.InversePermPackingSymmetryAdapterSpec := by
  intro n G₁ G₂ σ
  constructor
  · intro h x y hxy hpre
    exact h (σ.symm x) (σ.symm y) hpre (by simpa using hxy)
  · intro h u v huv himage
    exact h (σ u) (σ v) himage (by simpa using huv)

end BollobasEldridgePackDag.InversePermPackingSymmetryAdapter

#print axioms BollobasEldridgePackDag.InversePermPackingSymmetryAdapter.inv_perm_pack_sym_ok
