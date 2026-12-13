import ErdosGallaiGraphicDag.Specs
namespace ErdosGallaiGraphicDag.ReductionGate
open ErdosGallaiGraphicDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro necessary degreeCap sufficient n d hsorted
  exact ⟨necessary n d, sufficient degreeCap n d hsorted⟩
#print axioms reduction_gate_ok
end ErdosGallaiGraphicDag.ReductionGate
