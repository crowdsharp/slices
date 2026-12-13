import MoserWormCoverDag.Specs
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace MoserWormCoverDag.OriginAnchoredSub026MoserWormGate


theorem origin_sub026_moser_worm_gate_ok : MoserWormCoverDag.Specs.OriginAnchoredSub026MoserWormGateSpec := by
  rintro _ ⟨K, hconv, harea, hfin, hcover⟩
  refine ⟨K, hconv, harea, hfin, ?_⟩
  intro m w hw
  let v (j : Fin (m + 1)) (c : Fin 2) := w j c - w 0 c
  have hdelta (i j : Fin (m + 1)) (c : Fin 2) :
      v i c - v j c = w i c - w j c := by
    dsimp [v]
    ring
  have hv : Specs.IsPolygonalUnitWorm m v := by
    simpa only [Specs.IsPolygonalUnitWorm, hdelta] using hw
  obtain ⟨θ, tx, ty, h⟩ := hcover m v (fun c => sub_self (w 0 c)) hv
  let tx' := tx - Real.cos θ * w 0 0 + Real.sin θ * w 0 1
  let ty' := ty - Real.sin θ * w 0 0 - Real.cos θ * w 0 1
  refine ⟨θ, tx', ty', fun k => ?_⟩
  have hplaced : Specs.RigidPlacement θ tx' ty' (w k) =
      Specs.RigidPlacement θ tx ty (v k) := by
    funext c
    by_cases hc : c = 0 <;>
      simp only [Specs.RigidPlacement, hc, ite_true, ite_false, tx', ty', v] <;> ring
  rw [hplaced]
  exact h k

end MoserWormCoverDag.OriginAnchoredSub026MoserWormGate
