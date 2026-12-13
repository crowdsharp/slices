import WassersteinDualityDag.Specs

open scoped Classical

namespace WassersteinDualityDag.ReductionGate


theorem reduction_gate_ok : WassersteinDualityDag.Specs.ReductionGateSpec := by
  intro weak coupling cap
  refine ⟨weak, ?_⟩
  intro n D d P Q hD hd hdist hP hQ
  obtain ⟨π, hπ, hrow, hcol, hdiag⟩ :=
    coupling n P Q (fun i => (hd i).2) hP hQ
  have hmass : (∑ i : Fin n, ∑ j : Fin n, π i j) = 1 := by
    simpa only [hrow] using hP
  refine ⟨π, hπ, hrow, hcol, ?_⟩
  simpa only [hdiag] using
    cap n D d π hD (fun i => (hd i).1) (fun i j => ⟨hπ i j, hdist i j⟩) hmass

end WassersteinDualityDag.ReductionGate
