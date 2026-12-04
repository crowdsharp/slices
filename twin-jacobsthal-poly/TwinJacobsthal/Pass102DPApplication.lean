import TwinJacobsthal.Pass102DPMesh
import TwinJacobsthal.Pass102DPWindows

namespace TwinJacobsthal.Pass102.DPMesh

theorem mass_windows (a n : Nat) (hr : a+n≤32768) :
    upperMass (a+n) = upperMass a + windowSum (fun i => upperWeight i * logStep i) a n ∧
    lowerMass (a+n) = lowerMass a + windowSum (fun i => lowerWeight i * logStep i) a n :=
  ⟨window_from_steps _ _ upperVariation _ _ (fun k hk => (prefixes_of_row (by omega) (all_rows (a+k) (by omega))).1),
   window_from_steps _ _ lowerVariation _ _ (fun k hk => (prefixes_of_row (by omega) (all_rows (a+k) (by omega))).2)⟩

theorem variation_windows (a n : Nat) (hr : a+n<32768) :
    upperVariation (a+n) = upperVariation a +
      windowSum (fun i => distance (upperWeight (i+1)) (upperWeight i)) a n ∧
    lowerVariation (a+n) = lowerVariation a +
      windowSum (fun i => distance (lowerWeight (i+1)) (lowerWeight i)) a n :=
  ⟨variation_from_steps _ upperMass _ _ _ hr (fun k hk => (prefixes_of_row (by omega) (all_rows (a+k) (by omega))).1),
   variation_from_steps _ lowerMass _ _ _ hr (fun k hk => (prefixes_of_row (by omega) (all_rows (a+k) (by omega))).2)⟩

theorem certified_lower_update {i : Nat} (hlo : 2048≤i) (hhi : i<32256) (hf : lowerCut i≠0) :
    i<lowerCut i ∧ lowerCut i≤32256 ∧
    lower i + roundedCost lowerWeight lowerMass lowerVariation i (lowerCut i) (D-lower (lowerCut i)) ≤ D :=
  lower_update_of_row hlo hhi (all_rows i (by omega)) hf

end TwinJacobsthal.Pass102.DPMesh
