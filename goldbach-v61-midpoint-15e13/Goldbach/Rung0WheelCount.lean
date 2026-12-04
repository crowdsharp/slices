import Goldbach.Rung0CoreCount
import Goldbach.WheelWindowBounds

/-! Actual even and odd manuscript wheels satisfy all core-count hypotheses.
Only the input lower bound and parity remain; no window assumption is left. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting FixedPoint

def xMinCode : Interval := rational scale 999974 12

theorem xMin_ticks : xMinCode = ⟨83331166666666666666,83331166666666666667⟩ := by decide +kernel

theorem xMin_enclosure : Contains scale xMinCode (999974/12 : ℝ) :=
  rational_sound scale 999974 (by norm_num)

theorem xMin_even_lower {N : ℕ} (hN : 1000000 ≤ N) :
    (xMinCode.lo : ℝ)/(scale : ℝ) ≤ (evenLength N : ℝ) := by
  have hx := (contains_bounds (by norm_num [scale] : 0 < scale) xMin_enclosure).1
  have hn : (1000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hw := evenLength_common_lower N
  linarith

theorem xMin_odd_lower {N : ℕ} (hN : 1000000 ≤ N) :
    (xMinCode.lo : ℝ)/(scale : ℝ) ≤ (oddLength N : ℝ) := by
  have hx := (contains_bounds (by norm_num [scale] : 0 < scale) xMin_enclosure).1
  have hn : (1000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hw := oddLength_real_lower N
  linarith

theorem wheel_coprime_six : ∀ p ∈ primes.toFinset, Nat.Coprime 6 p := by
  intro p hp
  have hp' : p=5 ∨ p=7 := by simpa [primes] using hp
  rcases hp' with rfl | rfl <;> decide

theorem wheel_coprime_two : ∀ p ∈ primes.toFinset, Nat.Coprime 2 p := by
  intro p hp
  have hp' : p=5 ∨ p=7 := by simpa [primes] using hp
  rcases hp' with rfl | rfl <;> decide

theorem even_core_count {N : ℕ} (hN : 1000000 ≤ N) (he : N%2=0) :
    (evenLength N : ℝ)*goldbachDensity N primes.toFinset-8 ≤
      (survivorCount (Finset.range (evenLength N)) primes.toFinset (fun _ => True)
        (productBad N 1 6 (6+evenRho N)) : ℝ) :=
  core_survivor_lower N 1 6 (6+evenRho N) (evenLength N)
    (fun p _ => Nat.coprime_one_left p) wheel_coprime_six
    (even_shifted_window (by omega) he)

theorem odd_core_count {N : ℕ} (hN : 1000000 ≤ N) (ho : N%2=1) :
    (oddLength N : ℝ)*goldbachDensity N primes.toFinset-8 ≤
      (survivorCount (Finset.range (oddLength N)) primes.toFinset (fun _ => True)
        (productBad N 2 6 (6+oddRho N)) : ℝ) :=
  core_survivor_lower N 2 6 (6+oddRho N) (oddLength N)
    wheel_coprime_two wheel_coprime_six (odd_shifted_window (by omega) ho)

theorem even_normalized_core_count {N : ℕ} (hN : 1000000 ≤ N) (he : N%2=0) :
    (999775/1000000 : ℝ) ≤
      (survivorCount (Finset.range (evenLength N)) primes.toFinset (fun _ => True)
        (productBad N 1 6 (6+evenRho N)) : ℝ)/
        ((evenLength N : ℝ)*goldbachDensity N primes.toFinset) := by
  exact normalized_core_survivor_lower N 1 6 (6+evenRho N) (evenLength N)
    (by have := evenLength_at_million hN; omega)
    (fun p _ => Nat.coprime_one_left p) wheel_coprime_six (even_shifted_window (by omega) he)

theorem odd_normalized_core_count {N : ℕ} (hN : 1000000 ≤ N) (ho : N%2=1) :
    (999775/1000000 : ℝ) ≤
      (survivorCount (Finset.range (oddLength N)) primes.toFinset (fun _ => True)
        (productBad N 2 6 (6+oddRho N)) : ℝ)/
        ((oddLength N : ℝ)*goldbachDensity N primes.toFinset) := by
  exact normalized_core_survivor_lower N 2 6 (6+oddRho N) (oddLength N)
    (by have := oddLength_at_million hN; omega)
    wheel_coprime_two wheel_coprime_six (odd_shifted_window (by omega) ho)

end Rung0
end LogGridDP
end Goldbach
