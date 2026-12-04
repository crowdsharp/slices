import Pass109.RunningMaximum
import Pass108.OppermannGlobal

namespace Subcubic.Pass109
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
    (hf : Finite7080)
include hsq hsquare hpi hprime hupper hupperForm hlower hlowerForm hmertensU hmertensL hCU hCL hf


theorem primary_twenty_million (hg : GapBound 1724 (10^20)) {n : ℕ} (hn : 2 ≤ n) : BothAlmostPrime 3 n :=
  Pass108.primary_all hsq hsquare hpi hprime hupper hupperForm hlower hlowerForm hmertensU hmertensL hCU hCL
    (partial_7080_from_reciprocals hprime hf) hg hn

theorem backup_twenty_million (hg : GapBound 1724 (68*10^18)) {n : ℕ} (hn : 2 ≤ n) : BothAlmostPrime 3 n :=
  Pass108.backup_all hsq hsquare hpi hprime hupper hupperForm hlower hlowerForm hmertensU hmertensL hCU hCL
    (partial_7080_from_reciprocals hprime hf) hg hn

end Subcubic.Pass109
