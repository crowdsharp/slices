import TwinJacobsthal.Pass178RankinNumbers0
import TwinJacobsthal.Pass178RankinNumbers1
import TwinJacobsthal.Pass178RankinNumbers2
import TwinJacobsthal.Pass178RankinNumbers3

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section

theorem rankin_analytic_numbers_checked : RankinRowsChecked checkRankinAnalyticNumbers rankinBlocks :=
  (rankinAnalyticPage0.append rankinAnalyticPage1).append (rankinAnalyticPage2.append rankinAnalyticPage3)

/-- Certified real log and exponential bounds throughout the finite
Rankin interval. The `L1` enclosure is an input to its nested log bounds. -/
theorem rankin_box_with_real_bounds {L : ℝ} (hL : Real.log ((10:ℝ)^25) ≤ L) (hU : L ≤ 600) :
    ∃ block ∈ rankinBlocks, ∃ k : ℕ, ∃ box : RankinBox,
      block[k]? = some box ∧ logEndpoint (RankinBox.lna1e7 box) ≤ L ∧ L ≤ logEndpoint (RankinBox.lnb1e7 box) ∧
        (q6 (RankinBox.ln2a box):ℝ) ≤ Real.log L ∧ Real.log L ≤ (q6 (RankinBox.ln2b box):ℝ) ∧
        Real.log (Real.log L) ≤ (q6 (RankinBox.ln3b box):ℝ) ∧ RankinRealBounds box := by
  obtain ⟨block,hm,k,box,hbox,_,ha,hb,h₁,h₂,h₃⟩ := rankin_box_with_real_logs hL hU
  exact ⟨block,hm,k,box,hbox,ha,hb,h₁,h₂,h₃,
    rankin_real_bounds_of_check (rankin_analytic_numbers_checked block hm k box hbox)⟩

end
end TwinJacobsthal.Pass178
