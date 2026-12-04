import TwinJacobsthal.Pass132TopAnchor

namespace TwinJacobsthal.Pass134
open Pass102.DPMesh
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem high_upper_band_check :
    (List.range 3072).all (fun j => decide (D+11 ≤ upper (29696+j))) = true := by
  decide +kernel

theorem high_upper_band_entry {i : ℕ} (hi : 29696 ≤ i) (hit : i ≤ 32768) :
    D+11 ≤ upper i := by
  by_cases he : i = 32768
  · rw [he,Pass129.stored_top_upper.2]
  have hj : i-29696 ∈ List.range 3072 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp high_upper_band_check (i-29696) hj
  have hn : 29696+(i-29696)=i := by omega
  simpa only [hn,decide_eq_true_eq] using h

end TwinJacobsthal.Pass134
