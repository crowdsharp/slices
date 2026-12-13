import WoodallDicutDijoinDag.Specs

open scoped Classical

namespace WoodallDicutDijoinDag.ThreePlusDicutWoodallPackingGate


theorem tau3_woodall_gate_ok : WoodallDicutDijoinDag.Specs.ThreePlusDicutWoodallPackingGateSpec := by
  intro hOne hTwo hNone hTail n m τ u v hpos hsize
  have hmin (U : Finset (Fin n)) (hin : ∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U))
      (hout : ∃ e : Fin m, u e ∈ U ∧ v e ∉ U) :=
    hsize U (fun _ _ => True.intro) hin hout
  by_cases hcut : ∃ U : Finset (Fin n),
      (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) ∧ (∃ e : Fin m, u e ∈ U ∧ v e ∉ U)
  · have ht : τ = 1 ∨ τ = 2 ∨ 3 ≤ τ := by omega
    rcases ht with rfl | rfl | ht
    · exact hOne n m u v hmin
    · exact hTwo n m u v hmin
    · exact hTail n m τ u v ht hcut hmin
  · exact hNone n m τ u v hpos hcut

end WoodallDicutDijoinDag.ThreePlusDicutWoodallPackingGate
