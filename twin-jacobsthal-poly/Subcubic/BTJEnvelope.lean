import Subcubic.BTJWheelShift
import BrunTitchmarsh.JEnvelopeTransfer
import BrunTitchmarsh.RefinedJErrors

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
theorem jSum_eta_error_floor_of_count {M : ℕ} (hM : 0 < M) {K : ℝ}
    (hK : 0 ≤ K)
    (hE : ∀ X : ℝ, 0 ≤ X → |jCount M X-density M*X| ≤ K*Real.sqrt X)
    {X : ℝ} (hX : 1 ≤ X) :
    |jSum M X-density M*(Real.log X+selbergEta M)| ≤
      3*K/Real.sqrt ⌊X⌋₊+density M/(⌊X⌋₊ : ℝ) := by
  apply BrunTitchmarsh.jSum_eta_error_floor_of_count <;> assumption

theorem jSum_eta_error_ge_four_of_count {M : ℕ} (hM : 0 < M) {K C : ℝ}
    (hK : 0 ≤ K)
    (hE : ∀ X : ℝ, 0 ≤ X → |jCount M X-density M*X| ≤ K*Real.sqrt X)
    (hC : (7/2 : ℝ)*K+(2/3 : ℝ)*density M ≤ C)
    {X : ℝ} (hX : 4 ≤ X) :
    |jSum M X-density M*(Real.log X+selbergEta M)| ≤ C/Real.sqrt X := by
  apply BrunTitchmarsh.jSum_eta_error_ge_four_of_count <;> assumption

theorem jSum_small_of_six_dvd {M : ℕ} (hM : 6 ∣ M)
    {X : ℝ} (hX : 1 ≤ X) (hX4 : X ≤ 4) : jSum M X = 1 := by
  apply BrunTitchmarsh.jSum_small_of_six_dvd <;> assumption

theorem log_error_extend_down_to_one {ρ C η X : ℝ} (hρ : 0 ≤ ρ)
    (hC : 6*ρ ≤ C) (h4 : |1-ρ*(Real.log 4+η)| ≤ C/2)
    (hX : 1 ≤ X) (hX4 : X ≤ 4) :
    |1-ρ*(Real.log X+η)| ≤ C/Real.sqrt X := by
  apply BrunTitchmarsh.log_error_extend_down_to_one <;> assumption

theorem jSum_eta_error_of_count {M : ℕ} (hM : 0 < M) (h6 : 6 ∣ M) {K C : ℝ}
    (hK : 0 ≤ K)
    (hE : ∀ X : ℝ, 0 ≤ X → |jCount M X-density M*X| ≤ K*Real.sqrt X)
    (hC : (7/2 : ℝ)*K+(2/3 : ℝ)*density M ≤ C)
    (hsmall : 6*density M ≤ C) {X : ℝ} (hX : 1 ≤ X) :
    |jSum M X-density M*(Real.log X+selbergEta M)| ≤ C/Real.sqrt X := by
  apply BrunTitchmarsh.jSum_eta_error_of_count <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset ArithmeticFunction
theorem jSum_210_eta_error_refined {X : ℝ} (hX : 1 ≤ X) :
    |jSum 210 X-density 210*(Real.log X+selbergEta 210)| ≤
      (4507/1250 : ℝ)/Real.sqrt X := by
  apply BrunTitchmarsh.jSum_210_eta_error_refined <;> assumption

end Subcubic.Wheel210.BT
