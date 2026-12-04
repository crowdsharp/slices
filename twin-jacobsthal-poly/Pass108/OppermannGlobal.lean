import Pass108.OppermannFinite
import Oppermann.MainTheorem
import Oppermann.BackupWindowMainTheorem
import Subcubic.GreavesLogProof

namespace Subcubic.Pass108
open Oppermann

variable (hsq : SquarefreeCountInput) (hsquare : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hprime : ReciprocalPrimeInput)
    {F f C₁ C₂ : ℝ → ℝ}
    (hupper : PublishedUpperSieveInput F C₁)
    (hupperForm : UpperClosedFormInput Real.eulerMascheroniConstant F)
    (hlower : PublishedLowerSieveInput f C₂)
    (hlowerForm : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hmertensU : MertensUpperInput Real.eulerMascheroniConstant)
    (hmertensL : MertensLowerInput Real.eulerMascheroniConstant)
    (hCU : UpperCoefficientInput C₁) (hCL : LowerCoefficientInput C₂)
    (hpartial : PartialMertensInput 7080 (113/100000))
include hsq hsquare hpi hprime hupper hupperForm hlower hlowerForm hmertensU hmertensL hCU hCL hpartial


theorem primary_all (hg : GapBound 1724 (10^20)) {n : ℕ} (hn : 2 ≤ n) : BothAlmostPrime 3 n := by
  by_cases h : n ≤ 57248328040473809
  · exact bothAlmostPrime_mono (by decide) (primary_finite hg hn h)
  apply Oppermann.large_range_bothAlmostPrime hsq hsquare hpi greaves_log_input hprime hupper hupperForm
    hlower hlowerForm hmertensU hmertensL hCU hCL hpartial hn
  exact bridge_analytic_overlap.2.1.le.trans (Nat.pow_le_pow_left (by omega) 2)

theorem backup_all (hg : GapBound 1724 (68*10^18)) {n : ℕ} (hn : 2 ≤ n) : BothAlmostPrime 3 n := by
  by_cases h : n ≤ 37538805677171082
  · exact bothAlmostPrime_mono (by decide) (backup_finite hg hn h)
  apply BackupWindow.large_range_bothAlmostPrime hsq hsquare hpi greaves_log_input hprime hupper hupperForm
    hlower hlowerForm hmertensU hmertensL hCU hCL hpartial hn
  exact Backup.analytic_overlap.2.1.le.trans (Nat.pow_le_pow_left (by omega) 2)
end Subcubic.Pass108
