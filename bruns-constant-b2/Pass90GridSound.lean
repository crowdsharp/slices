import Pass44MeshEvaluator
import Pass59FullVariation

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate43 Certificate44 Certificate55 Certificate57 Certificate59 Set MeasureTheory
open scoped BigOperators

noncomputable def gridNode (j : ℕ) : ℝ := (j:ℝ)/10000
private theorem grid_node_mem {j : ℕ} (h : j≤10000) : gridNode j∈Icc (0:ℝ) 1 := by
  have h' : (j:ℝ)≤10000 := by exact_mod_cast h
  exact ⟨by unfold gridNode; positivity,by unfold gridNode; linarith⟩

private theorem node_step (j : ℕ) : gridNode (j+1)=gridNode j+1/10000 := by unfold gridNode; push_cast; ring

private theorem grid_integrable {a b : ℕ} (ha : a≤b) (hb : b≤10000) :
    IntervalIntegrable squareCorrection volume (gridNode a) (gridNode b) := by
  have hab : gridNode a≤gridNode b := by unfold gridNode; gcongr
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact squareCorrection_continuousOn.mono (Icc_subset_Icc (grid_node_mem (ha.trans hb)).1 (grid_node_mem hb).2)

end TwinBrunSieve.Certificate90Vaaler
