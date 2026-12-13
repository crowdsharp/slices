import GallaiMilgramPathDag.Specs

open scoped Classical

namespace GallaiMilgramPathDag.ReductionGate


theorem reduction_gate_ok : GallaiMilgramPathDag.Specs.ReductionGateSpec := by
  classical
  intro witness n arc alpha hn bound
  obtain ⟨k, len, p, hinj, hind, hpaths, harcs, hcover⟩ := witness n arc hn
  let I := Finset.univ.image (fun r : Fin k => p r 0)
  have hc : I.card = k := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  refine ⟨k, len, p, ?_, hpaths, harcs, hcover⟩
  rw [← hc]
  apply bound I
  intro u hu v hv huv
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
  exact hind r s (fun h => huv (congrArg (fun r => p r 0) h))

end GallaiMilgramPathDag.ReductionGate
