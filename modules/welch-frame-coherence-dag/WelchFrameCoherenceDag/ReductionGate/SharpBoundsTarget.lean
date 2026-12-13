import WelchFrameCoherenceDag.Specs

open scoped Classical

namespace WelchFrameCoherenceDag.ReductionGate


theorem reduction_gate_ok : WelchFrameCoherenceDag.Specs.ReductionGateSpec := by
  intro hGram hLower hExtract d N v hd hN hv
  let G (i j : Fin N) : ℝ := (∑ a : Fin d, v i a * v j a) ^ 2
  have hdiag (i : Fin N) : G i i = 1 := by
    simp only [G, ← pow_two, hv i, one_pow]
  refine hExtract d N G hd hN hdiag ?_
  change ((N : ℝ) ^ 2) / (d : ℝ) ≤
    ∑ i : Fin N, ∑ j : Fin N, (∑ a : Fin d, v i a * v j a) ^ 2
  rw [hGram d N v]
  exact hLower d N v hd hv

end WelchFrameCoherenceDag.ReductionGate
