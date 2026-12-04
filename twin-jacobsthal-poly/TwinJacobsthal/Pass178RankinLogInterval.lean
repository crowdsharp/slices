import TwinJacobsthal.Pass178RankinLogs0
import TwinJacobsthal.Pass178RankinLogs1
import TwinJacobsthal.Pass178RankinLogs2
import TwinJacobsthal.Pass178RankinLogs3

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section

theorem rankin_logs_checked : RankinRowsChecked checkRankinLogs rankinBlocks :=
  (rankinLogsPage0.append rankinLogsPage1).append (rankinLogsPage2.append rankinLogsPage3)

/-- The selected box supplies its algebraic certificate and actual real
logarithm bounds up to the start of the Rankin ray. -/
theorem rankin_box_with_real_logs {L : ℝ} (hL : Real.log ((10:ℝ)^25) ≤ L) (hU : L ≤ 600) :
    ∃ block ∈ rankinBlocks, ∃ k : ℕ, ∃ box : RankinBox,
      block[k]? = some box ∧ checkRankinBoxAlgebra box = true ∧
        logEndpoint (RankinBox.lna1e7 box) ≤ L ∧ L ≤ logEndpoint (RankinBox.lnb1e7 box) ∧
        (q6 (RankinBox.ln2a box):ℝ) ≤ Real.log L ∧ Real.log L ≤ (q6 (RankinBox.ln2b box):ℝ) ∧
        Real.log (Real.log L) ≤ (q6 (RankinBox.ln3b box):ℝ) := by
  obtain ⟨block,hm,k,box,hbox,hcheck,ha,hb⟩ := rankin_box_of_log hL hU
  exact ⟨block,hm,k,box,hbox,hcheck,ha,hb,rankin_logs_of_check (rankin_logs_checked block hm k box hbox) ha hb⟩

end
end TwinJacobsthal.Pass178
