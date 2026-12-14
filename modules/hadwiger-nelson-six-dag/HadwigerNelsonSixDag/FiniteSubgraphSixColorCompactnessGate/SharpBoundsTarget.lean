import HadwigerNelsonSixDag.Specs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union

open scoped Classical

namespace HadwigerNelsonSixDag.FiniteSubgraphSixColorCompactnessGate


theorem de_bruijn_erdos_6col_gate_ok : HadwigerNelsonSixDag.Specs.FiniteSubgraphSixColorCompactnessGateSpec := by
  intro _ _ _ finiteColor
  classical
  let V := Fin 2 → ℝ
  let E := {e : V × V // (e.1 0-e.2 0)^2+(e.1 1-e.2 1)^2=1}
  let T := V → Fin 6
  letI : TopologicalSpace (Fin 6) := ⊥
  letI : DiscreteTopology (Fin 6) := ⟨rfl⟩
  let S (e : E) : Set T := {c | c e.val.1 ≠ c e.val.2}
  have hClosed (e : E) : IsClosed (S e) := by
    change IsClosed ((fun c : T => (c e.val.1,c e.val.2)) ⁻¹'
      {q : Fin 6 × Fin 6 | q.1 ≠ q.2})
    apply IsClosed.preimage
    · exact (continuous_apply e.val.1).prodMk (continuous_apply e.val.2)
    · exact isClosed_discrete _
  have hFinite (s : Finset E) : (⋂ e ∈ s, S e).Nonempty := by
    let points : Finset V := s.biUnion (fun e => {e.val.1,e.val.2})
    let idx := Fintype.equivFin ↥points
    let cfg (i : Fin (Fintype.card ↥points)) : Fin 2 → ℝ := (idx.symm i).val
    obtain ⟨c,hc⟩ := finiteColor _ cfg
    let extend : T := fun x => if hx : x ∈ points then c (idx ⟨x,hx⟩) else 0
    refine ⟨extend,Set.mem_iInter.mpr (fun e => Set.mem_iInter.mpr (fun he => ?_))⟩
    have hL : e.val.1 ∈ points := Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
    have hR : e.val.2 ∈ points := Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
    have hEdge := hc (idx ⟨e.val.1,hL⟩) (idx ⟨e.val.2,hR⟩) (by
      simpa [cfg] using e.property)
    simpa [S,extend,hL,hR] using hEdge
  obtain ⟨c,hc⟩ := CompactSpace.iInter_nonempty hClosed hFinite
  exact ⟨c,fun x y h => Set.mem_iInter.mp hc (⟨(x,y),h⟩ : E)⟩


end HadwigerNelsonSixDag.FiniteSubgraphSixColorCompactnessGate
