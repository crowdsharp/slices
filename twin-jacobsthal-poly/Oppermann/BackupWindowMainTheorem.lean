import Oppermann.BackupWindowComplete
import Oppermann.Backup

/-! Alternate main theorem via the backup analytic bound and seven-prime ladder. -/
namespace Oppermann.BackupWindow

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

theorem large_range_bothAlmostPrime {n : ℕ} (hn : 2 ≤ n) (hN : 135*10^31 ≤ n^2) :
    BothAlmostPrime 3 n := by
  have hNr : (N₀ : ℝ) ≤ (n : ℝ)^2 := by
    change ((135*10^31 : ℕ) : ℝ) ≤ (n : ℝ)^2
    exact_mod_cast hN
  have hroot : Real.sqrt ((n : ℝ)^2) = n := Real.sqrt_sq (Nat.cast_nonneg n)
  have hlbounds := lowerInterval_max_real_bounds hn
  have hubounds := upperInterval_max_real_bounds (by omega : 1 ≤ n)
  have hlcard : Real.sqrt ((n : ℝ)^2)-1 ≤ (lowerInterval n).card ∧
      ((lowerInterval n).card : ℝ) ≤ Real.sqrt ((n : ℝ)^2) := by
    rw [hroot, lowerInterval_card, Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hucard : Real.sqrt ((n : ℝ)^2)-1 ≤ (upperInterval n).card ∧
      ((upperInterval n).card : ℝ) ≤ Real.sqrt ((n : ℝ)^2) := by
    rw [hroot, upperInterval_card]
    constructor <;> linarith
  have hl := backup_window_witness hsq hsquare hpi hgreaves hprime hupper hupperForm hlower
    hlowerForm hmertensU hmertensL hCU hCL hpartial (lowerInterval_consecutive hn)
    hNr hlbounds.1 hlbounds.2 hlcard.1 hlcard.2
    (by intro a ha; exact_mod_cast Finset.le_max' (lowerInterval n) a ha)
  have hu := backup_window_witness hsq hsquare hpi hgreaves hprime hupper hupperForm hlower
    hlowerForm hmertensU hmertensL hCU hCL hpartial (upperInterval_consecutive (by omega : 1 ≤ n))
    hNr hubounds.1 hubounds.2 hucard.1 hucard.2
    (by intro a ha; exact_mod_cast Finset.le_max' (upperInterval n) a ha)
  rcases hl with ⟨a, ha, hωa⟩
  rcases hu with ⟨b, hb, hωb⟩
  exact ⟨⟨a, mem_lowerInterval.mp ha, hωa⟩, ⟨b, mem_upperInterval.mp hb, hωb⟩⟩

/-- The analytic large-range conclusion is now proved rather than assumed.
The published analytic results and the two external computations stay explicit. -/
theorem main_from_published_inputs
    (hgap : GapBound 1724 68000000000000000000)
    (hsmall : ∀ n, 2 ≤ n → n ≤ 70500000000000 → BothAlmostPrime 1 n)
    {n : ℕ} (hn : 2 ≤ n) : BothAlmostPrime 3 n := by
  apply Oppermann.Backup.main_from_external_inputs hgap hsmall _ hn
  intro n hn hN
  exact large_range_bothAlmostPrime hsq hsquare hpi hgreaves hprime hupper hupperForm hlower
    hlowerForm hmertensU hmertensL hCU hCL hpartial hn hN

end Published
end Oppermann.BackupWindow
