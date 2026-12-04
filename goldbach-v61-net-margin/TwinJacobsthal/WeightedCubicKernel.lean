import TwinJacobsthal.CubicEulerSummability
import Mathlib.Analysis.PSeries

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- Absolute coefficients with a real power weight, including the harmless zero index. -/
def kernelAbsWeight (f : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ := |f n| *(n:ℝ)^s

theorem kernelAbsWeight_nonneg (f : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    0 ≤ kernelAbsWeight f s n := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)

theorem kernelAbsWeight_zero (f : ℕ → ℝ) (s : ℝ) (h0 : f 0=0) :
    kernelAbsWeight f s 0=0 := by simp [kernelAbsWeight, h0]

theorem kernelAbsWeight_one (f : ℕ → ℝ) (s : ℝ) (h1 : f 1=1) :
    kernelAbsWeight f s 1=1 := by simp [kernelAbsWeight, h1]

theorem kernelAbsWeight_mul (f : ℕ → ℝ) (s : ℝ)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m*n)=f m*f n)
    {m n : ℕ} (h : m.Coprime n) :
    kernelAbsWeight f s (m*n)=kernelAbsWeight f s m*kernelAbsWeight f s n := by
  simp only [kernelAbsWeight, hmul h, abs_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem kernelAbsWeight_prime_power_zero (f : ℕ → ℝ) (s : ℝ) (p k : ℕ)
    (hz : f (p^k)=0) : kernelAbsWeight f s (p^k)=0 := by
  simp [kernelAbsWeight, hz]

/-- Convert rational coefficient bounds into real-power local bounds. -/
theorem kernelAbsWeight_prime_power_bound (f : ℕ → ℝ) {p k m : ℕ}
    {s A : ℝ} (hp : 0<p) (h : |f (p^k)| ≤ A/(p:ℝ)^m) :
    kernelAbsWeight f s (p^k) ≤ A*(p:ℝ)^(-(m:ℝ)+(k:ℝ)*s) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  unfold kernelAbsWeight
  calc
    |f (p^k)| *((p^k:ℕ):ℝ)^s ≤ (A/(p:ℝ)^m)*((p^k:ℕ):ℝ)^s :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by positivity) _)
    _ = A*(p:ℝ)^(-(m:ℝ)+(k:ℝ)*s) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul hp0.le,
        div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg,
        mul_assoc, ← Real.rpow_add hp0]
      exact hp0.le

theorem kernelAbsWeight_prime_power_le_pseries (f : ℕ → ℝ) {p k m : ℕ}
    {s A : ℝ} (hp : 1≤p) (hA : 0≤A)
    (he : -(m:ℝ)+(k:ℝ)*s ≤ -(3/2:ℝ))
    (h : |f (p^k)| ≤ A/(p:ℝ)^m) :
    kernelAbsWeight f s (p^k) ≤ A*(p:ℝ)^(-(3/2:ℝ)) := by
  exact (kernelAbsWeight_prime_power_bound f (by omega) h).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) he) hA)

theorem kernelAbsWeight_summable (f : ℕ → ℝ) (s A : ℝ) (hA : 0≤A)
    (h0 : f 0=0) (h1 : f 1=1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m*n)=f m*f n)
    (hz : ∀ p, p.Prime → ∀ k, f (p^(k+4))=0)
    (hl : ∀ p, p.Prime → kernelAbsWeight f s p+kernelAbsWeight f s (p^2)+
      kernelAbsWeight f s (p^3) ≤ A*(p:ℝ)^(-(3/2:ℝ))) :
    Summable (kernelAbsWeight f s) := by
  apply cubic_multiplicative_summable _ (fun n => A*(n:ℝ)^(-(3/2:ℝ)))
    (kernelAbsWeight_zero f s h0) (kernelAbsWeight_one f s h1)
    (kernelAbsWeight_nonneg f s) (kernelAbsWeight_mul f s hmul)
    (fun p hp k => kernelAbsWeight_prime_power_zero f s p _ (hz p hp k))
    (fun n => mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (((Real.summable_nat_rpow).mpr (by norm_num : -(3/2:ℝ)< -1)).mul_left A) hl

end
end TwinJacobsthal
