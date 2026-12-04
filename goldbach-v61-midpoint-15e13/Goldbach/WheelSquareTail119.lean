import BrunTitchmarsh.WheelSquareTail
import BrunTitchmarsh.Wheel210
import BrunTitchmarsh.PrimeSieve

open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
namespace Goldbach.PrimeWheel
open BrunTitchmarsh

def squareBudget (a : ℝ) : ℝ := 8/(35*a) + 106/(35*a^2)

theorem coprime_tail {z : ℕ} (hz : 2 ≤ z) :
    (∑' k : ℕ, (unitIndicator 210 (k+z) : ℝ) / ((k+z : ℕ) : ℝ)^2)
      ≤ squareBudget ((z:ℝ)-1) := by
  have ha : 0 < z-1 := by omega
  have H := wheel_reciprocal_square_tail (M := 210) (B := 53/35) (by norm_num)
    (fun x hx => by simpa [realError, density_210] using centered_discrepancy_210 hx)
    (t := ((z-1:ℕ):ℝ)) (by exact_mod_cast ha)
  rw [Nat.floor_natCast, show z-1+1=z by omega, density_210] at H
  rw [Nat.cast_sub (by omega : 1 ≤ z),Nat.cast_one] at H
  unfold squareBudget
  simpa only [div_mul_eq_div_div, show (106:ℝ)/35=2*(53/35) by norm_num] using H

theorem prime_tail {z : ℕ} (hz : 8 ≤ z) :
    (∑' k : ℕ, if Nat.Prime (k+z) then 1/((k+z : ℕ):ℝ)^2 else 0)
      ≤ squareBudget ((z:ℝ)-1) := by
  let w := fun k : ℕ => (unitIndicator 210 (k+z) : ℝ) / ((k+z : ℕ):ℝ)^2
  have hs : Summable w := (indicator_div_sq_summable 210).comp_injective
    (i := fun k : ℕ => k+z) (fun _ _ h => Nat.add_right_cancel h)
  have hw (k : ℕ) : (if Nat.Prime (k+z) then 1/((k+z : ℕ):ℝ)^2 else 0) ≤ w k := by
    by_cases hp : (k+z).Prime
    · have hc := prime_coprime_of_factors_le hp prime_factors_210_le (by omega : 7 < k+z)
      have he : unitIndicator 210 (k+z) = 1 := if_pos hc
      simp only [hp,if_true,w,he,Int.cast_one,le_refl]
    · simp only [hp,if_false,w]
      exact div_nonneg (by exact_mod_cast indicator_nonneg 210 _) (sq_nonneg _)
  have hp := Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) hw hs
  exact (hp.tsum_le_tsum hw hs).trans (coprime_tail (by omega))

/-- Finite prime supports may omit any primes and include the cutoff itself. -/
theorem finite_prime_tail {z : ℕ} (hz : 8 ≤ z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, z ≤ p ∧ p.Prime) :
    ∑ p ∈ P, 1/(p:ℝ)^2 ≤ squareBudget ((z:ℝ)-1) := by
  classical
  let f := fun k : ℕ => (unitIndicator 210 (k+z):ℝ)/((k+z:ℕ):ℝ)^2
  have hs : Summable f := (indicator_div_sq_summable 210).comp_injective
    (i := fun k : ℕ => k+z) (fun _ _ h => Nat.add_right_cancel h)
  calc
    _ = ∑ k ∈ P.image (fun p => p-z), f k := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro p hp
        have hc := prime_coprime_of_factors_le (hP p hp).2 prime_factors_210_le
          (lt_of_lt_of_le (by omega : 7 < z) (hP p hp).1)
        have he : unitIndicator 210 p = 1 := if_pos hc
        simp only [f,Nat.sub_add_cancel (hP p hp).1,he,Int.cast_one]
      · intro p hp q hq he
        have := (hP p hp).1
        have := (hP q hq).1
        change p-z=q-z at he
        omega
    _ ≤ ∑' k, f k := hs.sum_le_tsum _ (fun k _ =>
      div_nonneg (by exact_mod_cast indicator_nonneg 210 _) (sq_nonneg _))
    _ ≤ _ := coprime_tail (by omega)

/-- The integer ceiling preserves the inclusive real lower endpoint. -/
theorem real_cutoff_finite {x : ℝ} (hx : 7 < x) (P : Finset ℕ)
    (hP : ∀ p ∈ P, x ≤ (p:ℝ) ∧ p.Prime) :
    ∑ p ∈ P, 1/(p:ℝ)^2 ≤ squareBudget ((⌈x⌉₊:ℝ)-1) := by
  have h : (7:ℝ) < (⌈x⌉₊:ℝ) := hx.trans_le (Nat.le_ceil x)
  apply finite_prime_tail (by exact_mod_cast h)
  exact fun p hp => ⟨Nat.ceil_le.mpr (hP p hp).1,(hP p hp).2⟩

end Goldbach.PrimeWheel
