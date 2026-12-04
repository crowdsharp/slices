import Goldbach.Rung0Remainder

/-! Core survivor bound for the recorded first-rung support. This precedes
Richert deletions and does not certify the complete manuscript rung. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

theorem core_survivor_lower (M c d r L : ℕ)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p)
    (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ M) :
    (L : ℝ)*goldbachDensity M primes.toFinset-8 ≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c d r) : ℝ) := by
  apply (sub_le_sub_left (linear_error_le_eight M) _).trans
  exact empty_seed_survivor_lower M c d r L (by simpa using primes_valid)
    Wq prefix_levels_full hc hd hw

theorem core_denominator_lower (M L : ℕ) (hL : 83331 ≤ L) :
    (83331*(428571428571428/1000000000000000) : ℝ) ≤
      (L : ℝ)*goldbachDensity M primes.toFinset := by
  exact mul_le_mul (by exact_mod_cast hL) (density_lower_all_M M)
    (by norm_num) (Nat.cast_nonneg _)

theorem core_denominator_pos (M L : ℕ) (hL : 83331 ≤ L) :
    0 < (L : ℝ)*goldbachDensity M primes.toFinset :=
  lt_of_lt_of_le (by norm_num) (core_denominator_lower M L hL)

theorem relative_core_error (M L : ℕ) (hL : 83331 ≤ L) :
    8/((L : ℝ)*goldbachDensity M primes.toFinset) ≤ (225/1000000 : ℝ) := by
  have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8)
    (by norm_num : (0 : ℝ) < 83331*(428571428571428/1000000000000000))
    (core_denominator_lower M L hL)
  exact h.trans (by norm_num)

theorem normalized_core_survivor_lower (M c d r L : ℕ) (hL : 83331 ≤ L)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p)
    (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ M) :
    (999775/1000000 : ℝ) ≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c d r) : ℝ)/
        ((L : ℝ)*goldbachDensity M primes.toFinset) := by
  have hD := core_denominator_pos M L hL
  have h := div_le_div_of_nonneg_right (core_survivor_lower M c d r L hc hd hw) hD.le
  rw [sub_div,div_self (ne_of_gt hD)] at h
  have herr := relative_core_error M L hL
  linarith

end Rung0
end LogGridDP
end Goldbach
