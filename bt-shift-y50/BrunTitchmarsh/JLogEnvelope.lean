import BrunTitchmarsh.JHarmonicEnvelope
import BrunTitchmarsh.HarmonicLogError

/-! Logarithmic envelopes with an explicitly defined, convergent constant.
Its identification with the manuscript's prime-log constant remains separate. -/
namespace BrunTitchmarsh

noncomputable def jLogConstant (M : ℕ) : ℝ :=
  jConstant M + density M * Real.eulerMascheroniConstant

theorem jSum_floor (M : ℕ) (X : ℝ) : jSum M (⌊X⌋₊ : ℝ) = jSum M X := by
  simp [jSum]

theorem jSum_log_error_floor {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n)
    {X : ℝ} (hX : 1 ≤ X) :
    |jSum M X - density M * Real.log X - jLogConstant M| ≤
      3 * K / Real.sqrt ⌊X⌋₊ + density M / (⌊X⌋₊ : ℝ) := by
  have hn : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff _).mpr hX
  have h := jSum_harmonic_error hK hE hn
  rw [jSum_floor] at h
  calc
    _ = |(jSum M X - density M * (harmonic ⌊X⌋₊ : ℝ) - jConstant M) +
        density M * ((harmonic ⌊X⌋₊ : ℝ) - Real.log X - Real.eulerMascheroniConstant)| := by
      congr 1
      unfold jLogConstant
      ring
    _ ≤ |jSum M X - density M * (harmonic ⌊X⌋₊ : ℝ) - jConstant M| +
        |density M * ((harmonic ⌊X⌋₊ : ℝ) - Real.log X - Real.eulerMascheroniConstant)| := abs_add_le _ _
    _ ≤ 3 * K / Real.sqrt ⌊X⌋₊ + density M * (1 / (⌊X⌋₊ : ℝ)) := by
      apply add_le_add h
      rw [abs_mul, abs_of_nonneg (density_nonneg M)]
      exact mul_le_mul_of_nonneg_left (harmonic_floor_sub_log_gamma_abs hX) (density_nonneg M)
    _ = _ := by ring

theorem jSum_log_error_nat {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n)
    {N : ℕ} (hN : 1 ≤ N) :
    |jSum M (N : ℝ) - density M * Real.log N - jLogConstant M| ≤
      3 * K / Real.sqrt N + density M / (N : ℝ) := by
  simpa only [Nat.floor_natCast] using jSum_log_error_floor hK hE (X := (N : ℝ)) (by exact_mod_cast hN)

theorem jSum_210_log_error_floor {X : ℝ} (hX : 1 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * Real.log X - jLogConstant 210| ≤
      (35847 / 10000 : ℝ) / Real.sqrt ⌊X⌋₊ + (8 / 35 : ℝ) / (⌊X⌋₊ : ℝ) := by
  have h := jSum_log_error_floor (by norm_num : (0 : ℝ) ≤ 11949 / 10000)
    (fun n _ => jResidual_210_bound n) hX
  simpa only [density_210, show (3 : ℝ) * (11949 / 10000) = 35847 / 10000 by norm_num] using h

/-- Eliminate the floor from a square-root remainder for X≥4. -/
theorem sqrt_floor_comparison {X : ℝ} (hX : 4 ≤ X) :
    Real.sqrt X ≤ (7 / 6 : ℝ) * Real.sqrt ⌊X⌋₊ := by
  have hf : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hx0 : 0 ≤ X := by linarith
  have hn0 : (0 : ℝ) ≤ ⌊X⌋₊ := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hx0
  have ht := Real.sq_sqrt hn0
  have hs0 := Real.sqrt_nonneg X
  have ht0 := Real.sqrt_nonneg (⌊X⌋₊ : ℝ)
  nlinarith [sq_nonneg (Real.sqrt X - (7 / 6 : ℝ) * Real.sqrt ⌊X⌋₊)]

theorem sqrt_div_floor_le {X : ℝ} (hX : 4 ≤ X) :
    Real.sqrt X / (⌊X⌋₊ : ℝ) ≤ (2 / 3 : ℝ) := by
  have hf : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hn0 : (0 : ℝ) < ⌊X⌋₊ := by linarith
  have hs := Real.sq_sqrt (by linarith : 0 ≤ X)
  have hs0 := Real.sqrt_nonneg X
  apply (div_le_iff₀ hn0).mpr
  nlinarith [sq_nonneg (Real.sqrt X - 2), sq_nonneg ((⌊X⌋₊ : ℝ) - 3)]

/-- A fully real-cutoff envelope; the constant still needs prime-log identification. -/
theorem jSum_210_log_error {X : ℝ} (hX : 4 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * Real.log X - jLogConstant 210| ≤
      (87 / 20 : ℝ) / Real.sqrt X := by
  have hn0 : (0 : ℝ) < ⌊X⌋₊ := by
    have h := Nat.lt_floor_add_one X
    linarith
  have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have ht0 : 0 < Real.sqrt ⌊X⌋₊ := Real.sqrt_pos.mpr hn0
  apply (jSum_210_log_error_floor (by linarith)).trans
  apply (le_div_iff₀ hs0).mpr
  have hratio : Real.sqrt X / Real.sqrt ⌊X⌋₊ ≤ (7 / 6 : ℝ) :=
    (div_le_iff₀ ht0).mpr (sqrt_floor_comparison hX)
  have hratio' := sqrt_div_floor_le hX
  calc
    _ = (35847 / 10000 : ℝ) * (Real.sqrt X / Real.sqrt ⌊X⌋₊) +
        (8 / 35 : ℝ) * (Real.sqrt X / (⌊X⌋₊ : ℝ)) := by ring
    _ ≤ (35847 / 10000 : ℝ) * (7 / 6) + (8 / 35 : ℝ) * (2 / 3) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hratio (by norm_num))
        (mul_le_mul_of_nonneg_left hratio' (by norm_num))
    _ ≤ _ := by norm_num

theorem jSum_210_log_lower {X : ℝ} (hX : 4 ≤ X) :
    (8 / 35 : ℝ) * Real.log X + jLogConstant 210 -
      (87 / 20 : ℝ) / Real.sqrt X ≤ jSum 210 X := by
  have h := (abs_le.mp (jSum_210_log_error hX)).1
  linarith

end BrunTitchmarsh
