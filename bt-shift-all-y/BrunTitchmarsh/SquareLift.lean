import BrunTitchmarsh.SquarefreeConvolution
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.GCDMonoid.Nat

/-! Arithmetic functions supported on squares. This is a genuine square-lift,
with its value and multiplicativity proved before use in inclusion-exclusion.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem isSquare_mul_iff_of_coprime {m n : ℕ} (hc : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h.exists_sq
    have hu : IsUnit (GCDMonoid.gcd m n) := by
      change IsUnit (Nat.gcd m n)
      rw [hc.gcd_eq_one]
      exact isUnit_one
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hu hr
    have hu' : IsUnit (GCDMonoid.gcd n m) := by simpa [gcd_comm] using hu
    obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hu' (by simpa [Nat.mul_comm] using hr)
    exact ⟨(isSquare_iff_exists_sq m).mpr ⟨a, ha⟩,
      (isSquare_iff_exists_sq n).mpr ⟨b, hb⟩⟩
  · exact fun h => h.1.mul h.2

noncomputable def squareLift (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if IsSquare n then f n.sqrt else 0, by simp⟩

theorem squareLift_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    squareLift f n = if IsSquare n then f n.sqrt else 0 := by
  classical
  rfl

theorem squareLift_sq (f : ArithmeticFunction ℝ) (n : ℕ) :
    squareLift f (n ^ 2) = f n := by
  rw [squareLift_apply, if_pos ((isSquare_iff_exists_sq _).mpr ⟨n, rfl⟩), Nat.sqrt_eq']

theorem squareLift_eq_zero {f : ArithmeticFunction ℝ} {n : ℕ} (hn : ¬IsSquare n) :
    squareLift f n = 0 := by rw [squareLift_apply, if_neg hn]

theorem squareLift_multiplicative {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (squareLift f).IsMultiplicative := by
  refine ⟨by simpa using (squareLift_sq f 1).trans hf.map_one, ?_⟩
  intro m n hc
  by_cases hm : IsSquare m
  · by_cases hn : IsSquare n
    · obtain ⟨a, rfl⟩ := hm.exists_sq
      obtain ⟨b, rfl⟩ := hn.exists_sq
      rw [← mul_pow, squareLift_sq, squareLift_sq, squareLift_sq]
      exact hf.map_mul_of_coprime
        ((Nat.coprime_pow_right_iff (by norm_num : 0 < 2) a b).mp
          ((Nat.coprime_pow_left_iff (by norm_num : 0 < 2) a (b ^ 2)).mp hc))
    · rw [squareLift_eq_zero hn, mul_zero, squareLift_eq_zero]
      exact fun h => hn ((isSquare_mul_iff_of_coprime hc).mp h).2
  · rw [squareLift_eq_zero hm, zero_mul, squareLift_eq_zero]
    exact fun h => hm ((isSquare_mul_iff_of_coprime hc).mp h).1

/-- Restricting a square-lift to the wheel is the same as restricting its roots. -/
theorem coprimeRestriction_squareLift (M : ℕ) (f : ArithmeticFunction ℝ) :
    coprimeRestriction M (squareLift f) = squareLift (coprimeRestriction M f) := by
  ext n
  by_cases hn : IsSquare n
  · obtain ⟨b, rfl⟩ := hn.exists_sq
    rw [coprimeRestriction_apply, squareLift_sq, squareLift_sq]
    simp only [coprimeRestriction_apply, Nat.coprime_pow_left_iff (by norm_num : 0 < 2)]
  · rw [coprimeRestriction_apply, squareLift_eq_zero hn, squareLift_eq_zero hn]
    split_ifs <;> rfl

end BrunTitchmarsh
