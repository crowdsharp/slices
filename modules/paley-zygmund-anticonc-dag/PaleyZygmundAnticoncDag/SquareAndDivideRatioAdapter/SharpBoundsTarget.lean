import PaleyZygmundAnticoncDag.Specs

namespace PaleyZygmundAnticoncDag.SquareAndDivideRatioAdapter

theorem sq_and_divide_pz_ok : Specs.SquareAndDivideRatioAdapterSpec := by
  intro lhs mid prob mom2 h0 hle hsq hpos
  apply (div_le_iff₀ hpos).mpr
  exact ((sq_le_sq₀ h0 (h0.trans hle)).mpr hle).trans hsq

#print axioms sq_and_divide_pz_ok
end PaleyZygmundAnticoncDag.SquareAndDivideRatioAdapter
