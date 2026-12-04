import Oppermann.BackupWindowSquareLoss

/-! Reduction of the backup window almost-prime count to the remaining weighted
upper-sieve comparison. All numerical lower and square losses are discharged. -/
namespace Oppermann.BackupWindow
open scoped BigOperators

theorem richert_backup_window_reduction
    (hsq : SquarefreeCountInput) (hsquare : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    {f C₂ : ℝ → ℝ} {N X : ℝ}
    (hlower : PublishedLowerSieveInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hmertens : MertensLowerInput Real.eulerMascheroniConstant) (hC : LowerCoefficientInput C₂)
    (hpartial : PartialMertensInput 7080 (113/100000))
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    (hN : (N₀ : ℝ) ≤ N) (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N)
    (hcardlo : Real.sqrt N-1 ≤ A.card) (hcardhi : (A.card : ℝ) ≤ Real.sqrt N)
    (hmax : ∀ a ∈ A, (a : ℝ) ≤ X) :
    (1.22567849 : ℝ)*Real.sqrt N/Real.log X - weightedSiftedSum A X (43/5) (157/50)/3 <
      (almostPrimeSet A 3).card := by
  have hL := lower_sieve_backup_window_final hsq hlower hform hmertens hC hpartial hA hN hXlo hXhi hcardlo
  have hB := square_loss_numeric hsquare hpi hN hXlo hXhi hA hcardhi
  have hR := richert_counting_rpow (k := 3) (k₁ := (43/5 : ℝ))
    (k₂ := (157/50 : ℝ)) (consecutivePositive_pos hA) hmax
    (base_real_gt_one.trans_le (hN.trans hXlo.le)) (by norm_num) (by norm_num) (by norm_num)
  dsimp [weightedSiftedSum]
  norm_num at hR
  ring_nf at hL hB hR ⊢
  linarith only [hL, hB, hR]

theorem richert_backup_window_from_published
    (hsq : SquarefreeCountInput) (hsquare : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {F f C₁ C₂ : ℝ → ℝ} {N X : ℝ}
    (hupper : PublishedUpperSieveInput F C₁)
    (hupperForm : UpperClosedFormInput Real.eulerMascheroniConstant F)
    (hlower : PublishedLowerSieveInput f C₂)
    (hlowerForm : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hmertensU : MertensUpperInput Real.eulerMascheroniConstant)
    (hmertensL : MertensLowerInput Real.eulerMascheroniConstant)
    (hCU : UpperCoefficientInput C₁) (hCL : LowerCoefficientInput C₂)
    (hpartial : PartialMertensInput 7080 (113/100000))
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    (hN : (N₀ : ℝ) ≤ N) (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N)
    (hcardlo : Real.sqrt N-1 ≤ A.card) (hcardhi : (A.card : ℝ) ≤ Real.sqrt N)
    (hmax : ∀ a ∈ A, (a : ℝ) ≤ X) :
    (1.22567849 : ℝ)*Real.sqrt N/Real.log X -
      weightedSieveBound (Real.sqrt N) X (43/5) (157/50) (13/200) 2 Real.eulerMascheroniConstant (113/100000) 115 / 3 <
        (almostPrimeSet A 3).card := by
  have hX := hN.trans hXlo.le
  have hR := richert_backup_window_reduction hsq hsquare hpi hlower hlowerForm hmertensL hCL
    hpartial hA hN hXlo hXhi hcardlo hcardhi hmax
  have hU := proposition44_window1_upper hgreaves hprime hupper hupperForm hmertensU hCU
    hpartial hA hcardhi (base_real_gt_one.trans_le hX)
    (by norm_num : (0 : ℝ) < 157/50) (by norm_num : (157/50 : ℝ) < 43/5)
    (effective_cutoff_uniform hX).2.le (by norm_num) (by norm_num)
  linarith

end Oppermann.BackupWindow
