import BrunTitchmarsh.ManuscriptWheelLemmas
import BrunTitchmarsh.WheelSieve
import Mathlib.Data.Int.Interval

/-! Wheel counts on arbitrary real intervals, including negative endpoints. -/
namespace BrunTitchmarsh
open Finset

noncomputable def integerInterval (α β : ℝ) : Finset ℤ := Ioc ⌊α⌋ ⌊β⌋

theorem mem_integerInterval {z : ℤ} {α β : ℝ} :
    z ∈ integerInterval α β ↔ α < (z : ℝ) ∧ (z : ℝ) ≤ β := by
  simp only [integerInterval, mem_Ioc, Int.floor_lt, Int.le_floor]

noncomputable def integerWheelInterval (Q : ℕ) (α β : ℝ) : Finset ℤ :=
  (integerInterval α β).filter (fun z => Int.gcd z Q = 1)

theorem mem_integerWheelInterval {Q : ℕ} {z : ℤ} {α β : ℝ} :
    z ∈ integerWheelInterval Q α β ↔ α < (z : ℝ) ∧ (z : ℝ) ≤ β ∧ Int.gcd z Q = 1 := by
  simp only [integerWheelInterval, mem_filter, mem_integerInterval, and_assoc]

theorem int_gcd_congr_mod {Q : ℕ} {a b : ℤ} (h : a % Q = b % Q) :
    Int.gcd a Q = Int.gcd b Q := by
  rw [← int_gcd_emod a Q, h, int_gcd_emod]

theorem int_gcd_add_period (Q : ℕ) (z t : ℤ) :
    Int.gcd (z + (Q : ℤ)*t) Q = Int.gcd z Q := by
  apply int_gcd_congr_mod
  simp

theorem integerWheelInterval_card_translate (Q : ℕ) (t : ℤ) (α β : ℝ) :
    (integerWheelInterval Q (α + (Q : ℝ)*t) (β + (Q : ℝ)*t)).card =
      (integerWheelInterval Q α β).card := by
  apply (Finset.card_bij (fun z _ => z + (Q : ℤ)*t) ?_ ?_ ?_).symm
  · intro z hz
    obtain ⟨hl,hu,hc⟩ := mem_integerWheelInterval.mp hz
    apply mem_integerWheelInterval.mpr
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, int_gcd_add_period]
    exact ⟨add_lt_add_right hl _, add_le_add_right hu _, hc⟩
  · intro a ha b hb he
    exact add_right_cancel he
  · intro z hz
    obtain ⟨hl,hu,hc⟩ := mem_integerWheelInterval.mp hz
    refine ⟨z-(Q : ℤ)*t, ?_, by ring⟩
    apply mem_integerWheelInterval.mpr
    have he : Int.gcd (z-(Q : ℤ)*t) Q = Int.gcd z Q := by
      simpa only [mul_neg, sub_eq_add_neg] using int_gcd_add_period Q z (-t)
    rw [he]
    push_cast
    exact ⟨by linarith, by linarith, hc⟩

theorem integerWheelInterval_card_nat {Q : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (integerWheelInterval Q α β).card = (wheelInterval Q α β).card := by
  apply Finset.card_bij (fun z _ => z.toNat)
  · intro z hz
    obtain ⟨hl,hu,hc⟩ := mem_integerWheelInterval.mp hz
    have hz0 : 0 ≤ z := by exact_mod_cast (le_of_lt (hα.trans_lt hl))
    have he : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    have hr : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast he
    rw [mem_wheelInterval hα hβ, hr]
    refine ⟨hl,hu,?_⟩
    have hg := congrArg (fun v : ℤ => Int.gcd v Q) he
    simpa only [Int.gcd_natCast_natCast, hc] using hg
  · intro a ha b hb he
    have ha0 : 0 ≤ a := by
      have h := (mem_integerWheelInterval.mp ha).1
      exact_mod_cast (hα.trans_lt h).le
    have hb0 : 0 ≤ b := by
      have h := (mem_integerWheelInterval.mp hb).1
      exact_mod_cast (hα.trans_lt h).le
    have h := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa only [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] using h
  · intro n hn
    obtain ⟨hl,hu,hc⟩ := (mem_wheelInterval hα hβ).mp hn
    refine ⟨n, ?_, by simp⟩
    apply mem_integerWheelInterval.mpr
    simpa only [Int.cast_natCast, Int.gcd_natCast_natCast] using And.intro hl ⟨hu,hc⟩

theorem exists_positive_wheel_translate {Q : ℕ} (hQ : 0 < Q) (α : ℝ) :
    ∃ t : ℕ, 0 ≤ α + (Q : ℝ)*t := by
  have hq : (0 : ℝ) < Q := by positivity
  obtain ⟨t,ht⟩ := exists_nat_gt (-α / (Q : ℝ))
  refine ⟨t, ?_⟩
  have h := (div_lt_iff₀ hq).mp ht
  nlinarith

theorem integerWheelInterval_error_transfer {Q : ℕ} (hQ : 0 < Q) {B : ℝ}
    (herror : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |intervalError Q u v| < B)
    {α β : ℝ} (hab : α ≤ β) :
    |((integerWheelInterval Q α β).card : ℝ) - density Q * (β-α)| < B := by
  obtain ⟨t,ht⟩ := exists_positive_wheel_translate hQ α
  have htβ : 0 ≤ β + (Q : ℝ)*t := by linarith
  have h := herror (α + (Q : ℝ)*t) (β + (Q : ℝ)*t) ht htβ
  have hc := integerWheelInterval_card_translate Q (t : ℤ) α β
  simp only [Int.cast_natCast] at hc
  rw [← hc, integerWheelInterval_card_nat ht htβ, wheelInterval_card (by linarith)]
  unfold intervalError at h
  convert h using 1
  congr 1
  ring

theorem integerWheelInterval_discrepancy {Q : ℕ} (hQ : 0 < Q) {α β : ℝ} (hab : α ≤ β) :
    |((integerWheelInterval Q α β).card : ℝ) - density Q * (β-α)| < wheelRhoReal Q :=
  integerWheelInterval_error_transfer hQ (fun _ _ hu hv => intervalError_sharp_abs_lt_pos hQ hu hv) hab

theorem integerWheelInterval_discrepancy_210 {Q : ℕ} (hQ : 0 < Q) (hdiv : Q ∣ 210)
    {α β : ℝ} (hab : α ≤ β) :
    |((integerWheelInterval Q α β).card : ℝ) - density Q * (β-α)| < (106 : ℝ)/35 :=
  integerWheelInterval_error_transfer hQ (fun _ _ hu hv => interval_discrepancy_divisor_210 hQ hdiv hu hv) hab

noncomputable def shiftedWheelInterval (Q : ℕ) (s : ℤ) (α β : ℝ) : Finset ℤ :=
  (integerInterval α β).filter (fun z => Int.gcd (z+s) Q = 1)

theorem mem_shiftedWheelInterval {Q : ℕ} {s z : ℤ} {α β : ℝ} :
    z ∈ shiftedWheelInterval Q s α β ↔ α < (z : ℝ) ∧ (z : ℝ) ≤ β ∧ Int.gcd (z+s) Q = 1 := by
  simp only [shiftedWheelInterval, mem_filter, mem_integerInterval, and_assoc]

theorem shiftedWheelInterval_card (Q : ℕ) (s : ℤ) (α β : ℝ) :
    (shiftedWheelInterval Q s α β).card = (integerWheelInterval Q (α+s) (β+s)).card := by
  apply Finset.card_bij (fun z _ => z+s)
  · intro z hz
    obtain ⟨hl,hu,hc⟩ := mem_shiftedWheelInterval.mp hz
    apply mem_integerWheelInterval.mpr
    push_cast
    exact ⟨by linarith,by linarith,hc⟩
  · intro a ha b hb he
    exact add_right_cancel he
  · intro z hz
    obtain ⟨hl,hu,hc⟩ := mem_integerWheelInterval.mp hz
    refine ⟨z-s, ?_, by ring⟩
    apply mem_shiftedWheelInterval.mpr
    simp only [sub_add_cancel]
    push_cast
    exact ⟨by linarith,by linarith,hc⟩

theorem shiftedWheelInterval_error_transfer {Q : ℕ} (hQ : 0 < Q) {B : ℝ}
    (herror : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |intervalError Q u v| < B)
    (s : ℤ) {α β : ℝ} (hab : α ≤ β) :
    |((shiftedWheelInterval Q s α β).card : ℝ) - density Q * (β-α)| < B := by
  rw [shiftedWheelInterval_card]
  have h := integerWheelInterval_error_transfer hQ herror (add_le_add_right hab (s : ℝ))
  convert h using 1
  congr 1
  ring

end BrunTitchmarsh
