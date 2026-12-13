import HarperIsoperimetryDag.Specs

namespace HarperIsoperimetryDag.ReductionGate
open HarperIsoperimetryDag.Specs

theorem reduction_gate_ok : ReductionGateSpec := by
  intro volume nesting compression d r A hr hA
  obtain ⟨S, hS, hcard, hcompression⟩ := compression d A
  obtain ⟨hball, hinit, hvolume⟩ := volume d r hr
  have hsize : (hammingBall d r).card ≤ S.card := by simpa only [hball, hcard] using hA
  exact hvolume.trans ((nesting d _ S hinit hS hsize).2.trans hcompression)

#print axioms reduction_gate_ok
end HarperIsoperimetryDag.ReductionGate
