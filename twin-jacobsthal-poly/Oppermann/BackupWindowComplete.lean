import Oppermann.BackupWindowWeightedMain
import Oppermann.BackupWindowWeightedSecondary
import Oppermann.BackupWindowWeightedRemainder

/-! Completed quantitative backup window and its almost-prime consequence. -/
namespace Oppermann.BackupWindow

theorem weighted_upper_numeric {N X : ℝ} (hN : (N₀ : ℝ) ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N) :
    weightedSieveBound (Real.sqrt N) X (43/5) (157/50) (13/200) 2
      Real.eulerMascheroniConstant (113/100000) 115 / 3 <
      (1.20981803 : ℝ)*Real.sqrt N/Real.log X := by
  have hX := hN.trans hXlo.le
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have hM := weighted_main_numeric hX (Real.sqrt_pos.mpr hNpos)
  have hS := weighted_secondary_numeric hN hXlo hXhi
  have hE := weighted_remainder_numeric hN hXlo hXhi
  unfold weightedSieveBound
  ring_nf at hM hS hE ⊢
  linarith only [hM, hS, hE]

section Published
variable (hsq : SquarefreeCountInput) (hsquare : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {F f C₁ C₂ : ℝ → ℝ}
    (hupper : PublishedUpperSieveInput F C₁)
    (hupperForm : UpperClosedFormInput Real.eulerMascheroniConstant F)
    (hlower : PublishedLowerSieveInput f C₂)
    (hlowerForm : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hmertensU : MertensUpperInput Real.eulerMascheroniConstant)
    (hmertensL : MertensLowerInput Real.eulerMascheroniConstant)
    (hCU : UpperCoefficientInput C₁) (hCL : LowerCoefficientInput C₂)
    (hpartial : PartialMertensInput 7080 (113/100000))
include hsq hsquare hpi hgreaves hprime hupper hupperForm hlower hlowerForm hmertensU hmertensL hCU hCL hpartial

theorem backup_window_count_strong_margin {N X : ℝ} {A : Finset ℕ} (hA : ConsecutivePositive A)
    (hN : (N₀ : ℝ) ≤ N) (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N)
    (hcardlo : Real.sqrt N-1 ≤ A.card) (hcardhi : (A.card : ℝ) ≤ Real.sqrt N)
    (hmax : ∀ a ∈ A, (a : ℝ) ≤ X) :
    (0.01586 : ℝ)*Real.sqrt N/Real.log X < (almostPrimeSet A 3).card := by
  have hR := richert_backup_window_from_published hsq hsquare hpi hgreaves hprime hupper hupperForm
    hlower hlowerForm hmertensU hmertensL hCU hCL hpartial hA hN hXlo hXhi hcardlo hcardhi hmax
  have hU := weighted_upper_numeric hN hXlo hXhi
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have hT := div_pos (Real.sqrt_pos.mpr hNpos) (Real.log_pos (base_real_gt_one.trans_le (hN.trans hXlo.le)))
  ring_nf at hR hU hT ⊢
  linarith only [hR, hU, hT]

theorem backup_window_count_margin {N X : ℝ} {A : Finset ℕ} (hA : ConsecutivePositive A)
    (hN : (N₀ : ℝ) ≤ N) (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N)
    (hcardlo : Real.sqrt N-1 ≤ A.card) (hcardhi : (A.card : ℝ) ≤ Real.sqrt N)
    (hmax : ∀ a ∈ A, (a : ℝ) ≤ X) :
    (0.01585 : ℝ)*Real.sqrt N/Real.log X < (almostPrimeSet A 3).card := by
  have hR := richert_backup_window_from_published hsq hsquare hpi hgreaves hprime hupper hupperForm
    hlower hlowerForm hmertensU hmertensL hCU hCL hpartial hA hN hXlo hXhi hcardlo hcardhi hmax
  have hU := weighted_upper_numeric hN hXlo hXhi
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have hT := div_pos (Real.sqrt_pos.mpr hNpos) (Real.log_pos (base_real_gt_one.trans_le (hN.trans hXlo.le)))
  ring_nf at hR hU hT ⊢
  linarith only [hR, hU, hT]

theorem backup_window_witness {N X : ℝ} {A : Finset ℕ} (hA : ConsecutivePositive A)
    (hN : (N₀ : ℝ) ≤ N) (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N)
    (hcardlo : Real.sqrt N-1 ≤ A.card) (hcardhi : (A.card : ℝ) ≤ Real.sqrt N)
    (hmax : ∀ a ∈ A, (a : ℝ) ≤ X) : ∃ a ∈ A, omega a ≤ 3 := by
  have hm := backup_window_count_margin hsq hsquare hpi hgreaves hprime hupper hupperForm hlower
    hlowerForm hmertensU hmertensL hCU hCL hpartial hA hN hXlo hXhi hcardlo hcardhi hmax
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have hlog := Real.log_pos (base_real_gt_one.trans_le (hN.trans hXlo.le))
  exact interval_real_count_pos_implies_witness ((by positivity :
    0 < (0.01585 : ℝ)*Real.sqrt N/Real.log X).trans hm)

end Published
end Oppermann.BackupWindow
