import TwinJacobsthal.Pass178RankinPage0
import TwinJacobsthal.Pass178RankinPage1
import TwinJacobsthal.Pass178RankinPage2
import TwinJacobsthal.Pass178RankinPage3

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section

def rankinBlocks : List (Array RankinBox) :=
  (rankinBlocks0 ++ rankinBlocks1) ++ (rankinBlocks2 ++ rankinBlocks3)

theorem rankin_grid_covers : RankinCovered rankinBlocks 575646270 6000000000 :=
  (rankinCover0.append rankinCover1).append (rankinCover2.append rankinCover3)

/-- Every log in the finite range of Theorem 2.4(2) lies in a certified
Rankin box, including the transition point to the ray. -/
theorem rankin_box_of_log {L : ℝ} (hL : Real.log ((10:ℝ)^25) ≤ L) (hU : L ≤ 600) :
    ∃ block ∈ rankinBlocks, ∃ k : ℕ, ∃ box : RankinBox,
      block[k]? = some box ∧ checkRankinBoxAlgebra box = true ∧
        logEndpoint (RankinBox.lna1e7 box) ≤ L ∧ L ≤ logEndpoint (RankinBox.lnb1e7 box) :=
  rankin_grid_covers L (rankin_first_endpoint_le_log_power.trans hL)
    (by simpa only [show logEndpoint 6000000000 = 600 by norm_num [logEndpoint]] using hU)

end
end TwinJacobsthal.Pass178
