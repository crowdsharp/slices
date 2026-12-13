import LebesgueDiameterCoverDag.Specs
import Mathlib.Tactic.Ring

namespace LebesgueDiameterCoverDag.Sub084OriginAnchoredLebesgueCoverGate

open Specs

theorem sub084_lebesgue_cover_gate_ok : Sub084OriginAnchoredLebesgueCoverGateSpec := by
  rintro ⟨K, hK, harea, hfinite, horigin⟩
  refine ⟨K, hK, harea, hfinite, ?_⟩
  intro m S hdiam
  let T (i : Fin (m + 1)) (c : Fin 2) := S i c - S 0 c
  have hzero c : T 0 c = 0 := sub_self _
  have hT (i j : Fin (m + 1)) (c : Fin 2) : T i c - T j c = S i c - S j c := by
    dsimp [T]
    ring
  obtain ⟨theta, x, y, hmem⟩ := horigin m T hzero (fun i j => by simpa only [hT] using hdiam i j)
  refine ⟨theta, x - (Real.cos theta * S 0 0 - Real.sin theta * S 0 1),
    y - (Real.sin theta * S 0 0 + Real.cos theta * S 0 1), fun i => ?_⟩
  convert hmem i using 1
  funext c
  by_cases hc : c = 0 <;> simp [hc, T] <;> ring

#print axioms sub084_lebesgue_cover_gate_ok

end LebesgueDiameterCoverDag.Sub084OriginAnchoredLebesgueCoverGate
