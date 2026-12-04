import TwinJacobsthal.Pass160SweepNorm
import TwinJacobsthal.Pass146ChildBand

namespace TwinJacobsthal.Pass162
open Pass126 Pass127 Pass128 Pass138 Pass139 Pass160
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Route a prime through the even-grid bin containing it, then subtract
one whole sieve unit for the divided level. -/
def twoTickChild (z : ℝ) (i p : ℕ) : ℕ := 2*(meshIndex z i p/2)-1024

theorem two_tick_child_at {z : ℝ} (hz : 1 < z) {i j p : ℕ}
    (hi : 0 < i) (hj : 1024 ≤ j) (he : j % 2 = 0)
    (hp : p ∈ primeBin (meshCut z i (j+2)) (meshCut z i j)) :
    twoTickChild z i p = j-1024 ∧ (p:ℝ)^(((j-1024:ℕ):ℝ)/1024) ≤ dividedLevel z i p := by
  have hm := mem_primeBin.mp hp
  have h := Pass146.mesh_index_in_range hz hi (by omega : 0 < j) (by omega : 0 < j+2) hm.1 hm.2.1 hm.2.2
  exact ⟨by unfold twoTickChild; omega, divided_level_from_cut hz hj hm.1.one_lt hm.2.2⟩

/-- A checked height at the bin's lower cut suffices for the child log
threshold even when the prime lies on a mesh boundary. -/
theorem log_ready_at_cut {z x : ℝ} (hz : 1 < z) {i k H : ℕ} (hi : 0 < i) (hk : 0 < k)
    (hx : meshCut z i k ≤ x) (hheight : ((k*H:ℕ):ℝ) ≤ (i:ℝ)*Real.log z) :
    (H:ℝ) ≤ Real.log x := by
  have h := (log_scale_above_mesh hz hi hk hx).2
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  push_cast at hheight
  exact le_of_mul_le_mul_left (hheight.trans h) hkR

end
end TwinJacobsthal.Pass162
