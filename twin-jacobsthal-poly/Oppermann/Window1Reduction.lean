import Oppermann.Window1SquareLoss

/-! Reduction of the Window 1 almost-prime count to the remaining weighted
upper-sieve comparison. All numerical lower and square losses are discharged. -/
namespace Oppermann.Window1
open scoped BigOperators

theorem richert_window1_reduction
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
    (1.28021650 : ℝ)*Real.sqrt N/Real.log X - weightedSiftedSum A X (87/10) (78/25)/3 <
      (almostPrimeSet A 3).card := by
  have hL := lower_sieve_window1_final hsq hlower hform hmertens hC hpartial hA hN hXlo hXhi hcardlo
  have hB := square_loss_numeric hsquare hpi hN hXlo hXhi hA hcardhi
  have hR := richert_counting_rpow (k := 3) (k₁ := (87/10 : ℝ))
    (k₂ := (78/25 : ℝ)) (consecutivePositive_pos hA) hmax
    (base_real_gt_one.trans_le (hN.trans hXlo.le)) (by norm_num) (by norm_num) (by norm_num)
  dsimp [weightedSiftedSum]
  norm_num at hR
  ring_nf at hL hB hR ⊢
  linarith only [hL, hB, hR]

theorem richert_window1_from_published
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
    (1.28021650 : ℝ)*Real.sqrt N/Real.log X -
      weightedSieveBound (Real.sqrt N) X (87/10) (78/25) (8/125) 2 Real.eulerMascheroniConstant (113/100000) 115 / 3 <
        (almostPrimeSet A 3).card := by
  have hX := hN.trans hXlo.le
  have hR := richert_window1_reduction hsq hsquare hpi hlower hlowerForm hmertensL hCL
    hpartial hA hN hXlo hXhi hcardlo hcardhi hmax
  have hU := proposition44_window1_upper hgreaves hprime hupper hupperForm hmertensU hCU
    hpartial hA hcardhi (base_real_gt_one.trans_le hX)
    (by norm_num : (0 : ℝ) < 78/25) (by norm_num : (78/25 : ℝ) < 87/10)
    (effective_cutoff_uniform hX).2.le (by norm_num) (by norm_num)
  linarith

end Oppermann.Window1
