import Goldbach.Wheel
import Goldbach.FixedPoint

/-! The shared real lower window length used by the verifier applies to
both actual shifted wheels, including the integer rounding at one million. -/
set_option Elab.async false
noncomputable section
namespace Goldbach

theorem evenLength_common_lower (N : ℕ) : ((N : ℝ)-26)/12 ≤ (evenLength N : ℝ) := by
  have h : (N : ℝ) ≤ 6*(evenLength N : ℝ)+15 := by exact_mod_cast evenLength_lower N
  have hL : (0 : ℝ) ≤ evenLength N := Nat.cast_nonneg _
  linarith

theorem oddLength_real_lower (N : ℕ) : ((N : ℝ)-26)/12 ≤ (oddLength N : ℝ) := by
  have h : (N : ℝ) ≤ 12*(oddLength N : ℝ)+26 := by exact_mod_cast oddLength_lower N
  linarith

theorem evenLength_at_million {N : ℕ} (hN : 1000000 ≤ N) : 166665 ≤ evenLength N := by
  have h := evenLength_lower N
  omega

theorem oddLength_at_million {N : ℕ} (hN : 1000000 ≤ N) : 83332 ≤ oddLength N := by
  have h := oddLength_lower N
  omega

theorem even_shifted_window {N : ℕ} (hN : 28 ≤ N) (he : N%2=0) :
    ∀ t < evenLength N, 1*(6*t+(6+evenRho N)) ≤ N := by
  intro t ht
  have h := (even_wheel hN he (by omega : 1 ≤ t+1) (by omega : t+1 ≤ evenLength N)).1
  omega

theorem odd_shifted_window {N : ℕ} (hN : 27 ≤ N) (ho : N%2=1) :
    ∀ t < oddLength N, 2*(6*t+(6+oddRho N)) ≤ N := by
  intro t ht
  have h := (odd_wheel hN ho (by omega : 1 ≤ t+1) (by omega : t+1 ≤ oddLength N)).1
  omega

end Goldbach
