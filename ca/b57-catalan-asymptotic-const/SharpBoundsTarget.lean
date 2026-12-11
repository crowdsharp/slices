import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sharp Catalan Upper Bound:
    for all `n ≥ 1`, `C_n ≤ C · 4^n / ((n + 1) √(π n))` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℝ) ≤ C * (4 : ℝ) ^ n / (((n : ℝ) + 1) * Real.sqrt (Real.pi * (n : ℝ)))

end SharpBounds

namespace SharpBounds

private theorem centralChooseBound (n : ℕ) :
    (Nat.choose (2*n) n : ℝ) * Real.sqrt (Real.pi * (n:ℝ)) ≤ (4:ℝ)^n := by
  let b : ℝ := Nat.choose (2*n) n
  have hfac : b * ((Nat.factorial n : ℝ)^2) = (Nat.factorial (2*n) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n=n by omega, mul_assoc, ← pow_two] at h
    dsimp only [b]
    exact_mod_cast h
  have hWal : Real.Wallis.W n * (2*(n:ℝ)+1) * b^2 = ((4:ℝ)^n)^2 := by
    have hpow : (2:ℝ)^(4*n) = ((4:ℝ)^n)^2 := by
      calc
        (2:ℝ)^(4*n) = ((2:ℝ)^4)^n := pow_mul _ _ _
        _ = ((4:ℝ)^2)^n := by norm_num
        _ = ((4:ℝ)^n)^2 := by rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
    rw [Real.Wallis.W_eq_factorial_ratio]
    change (2:ℝ)^(4*n) * (Nat.factorial n:ℝ)^4 /
      ((Nat.factorial (2*n):ℝ)^2*(2*(n:ℝ)+1)) * (2*(n:ℝ)+1)*b^2 = _
    rw [← hfac,hpow]
    have hb : b ≠ 0 := by
      dsimp [b]
      exact_mod_cast (Nat.choose_pos (show n ≤ 2*n by omega)).ne'
    have hf : (Nat.factorial n:ℝ) ≠ 0 := by positivity
    have hn : 2*(n:ℝ)+1 ≠ 0 := by positivity
    field_simp [hb,hf,hn]
  have hr : (2*(n:ℝ)) / (2*(n:ℝ)+1) ≤ (2*(n:ℝ)+1) / (2*(n:ℝ)+2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hW := (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ Real.pi / 2)).trans
    (Real.Wallis.le_W n)
  have hp : Real.pi*(n:ℝ) ≤ Real.Wallis.W n*(2*(n:ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ 2*(n:ℝ)+1)
    convert hh using 1
    field_simp
    <;> ring
  have hsq : (b * Real.sqrt (Real.pi * (n:ℝ)))^2 ≤ ((4:ℝ)^n)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hWal]
    exact (mul_le_mul_of_nonneg_left hp (sq_nonneg b)).trans_eq (mul_comm _ _)
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

theorem target_bound : target_pred (1 : ℝ) := by
  intro n hn
  have hd : n+1 ∣ Nat.choose (2*n) n := Nat.succ_dvd_centralBinom n
  rw [one_mul, Nat.cast_div_charZero hd, Nat.cast_add, Nat.cast_one]
  have hs : 0 < Real.sqrt (Real.pi * (n:ℝ)) := by
    apply Real.sqrt_pos_of_pos
    exact mul_pos Real.pi_pos (by exact_mod_cast (show 0 < n by omega))
  apply (div_le_div_iff₀ (by positivity) (mul_pos (by positivity) hs)).mpr
  calc
    _ = (Nat.choose (2*n) n : ℝ) * Real.sqrt (Real.pi * (n:ℝ)) * ((n:ℝ)+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (centralChooseBound n) (by positivity)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
