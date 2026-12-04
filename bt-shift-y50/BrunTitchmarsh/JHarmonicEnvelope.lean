import BrunTitchmarsh.JPartialSummation
import BrunTitchmarsh.JCountEnvelope
import BrunTitchmarsh.AbelSquareRootTail

/-! A convergent constant term and an explicit remainder for the Selberg J sum.
Identification with the manuscript's prime-log constant is a separate obligation. -/
namespace BrunTitchmarsh
open Finset

theorem jResidual_term_bound {M : ℕ} {K : ℝ}
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n) {n : ℕ} (hn : 1 ≤ n) :
    |jResidual M n / ((n : ℝ) * (n + 1 : ℕ))| ≤ K * abelSqrtWeight n := by
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) * (n + 1 : ℕ) by positivity)]
  calc
    _ ≤ (K * Real.sqrt n) / ((n : ℝ) * (n + 1 : ℕ)) :=
      div_le_div_of_nonneg_right (hE n hn) (by positivity)
    _ = K * (Real.sqrt n / n) / (n + 1 : ℕ) := by ring
    _ = K * (1 / Real.sqrt n) / (n + 1 : ℕ) := by rw [Real.sqrt_div_self']
    _ = _ := by
      simp only [abelSqrtWeight, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
      ring

theorem jResidual_series_summable {M : ℕ} {K : ℝ}
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n) :
    Summable (fun k : ℕ => jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))) := by
  have hs := (abelSqrtWeight_summable.comp_injective
    (i := fun k : ℕ => k + 1) (fun _ _ h => Nat.add_right_cancel h)).mul_left K
  apply Summable.of_norm_bounded _ hs
  intro k
  simpa only [Real.norm_eq_abs, Function.comp_def] using
    jResidual_term_bound hE (by omega : 1 ≤ k + 1)

theorem jResidual_series_tail {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n)
    {N : ℕ} (hN : 1 ≤ N) :
    |∑' k : ℕ, jResidual M (k + N) / (((k + N : ℕ) : ℝ) * (k + N + 1 : ℕ))| ≤
      2 * K / Real.sqrt N := by
  have hs := (abelSqrtWeight_summable.comp_injective
    (i := fun k : ℕ => k + N) (fun _ _ h => Nat.add_right_cancel h)).mul_left K
  have h := tsum_of_norm_bounded (f := fun k : ℕ =>
      jResidual M (k + N) / (((k + N : ℕ) : ℝ) * (k + N + 1 : ℕ))) hs.hasSum (fun k => by
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      jResidual_term_bound hE (by omega : 1 ≤ k + N))
  rw [Real.norm_eq_abs] at h
  simp only [Function.comp_def, tsum_mul_left] at h
  calc
    _ ≤ K * (∑' k : ℕ, abelSqrtWeight (k + N)) := h
    _ ≤ K * (2 / Real.sqrt N) := mul_le_mul_of_nonneg_left (abelSqrtWeight_tail hN) hK
    _ = _ := by ring

/-- A square-root count error produces a constant term with a 3K/sqrt N remainder. -/
theorem jSum_harmonic_error {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n) {N : ℕ} (hN : 1 ≤ N) :
    |jSum M (N : ℝ) - density M * (harmonic N : ℝ) - jConstant M| ≤ 3 * K / Real.sqrt N := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let S := ∑ k ∈ range L, jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))
  let T := ∑' k : ℕ, jResidual M (k + (L + 1)) /
    (((k + (L + 1) : ℕ) : ℝ) * (k + (L + 1) + 1 : ℕ))
  have hsplit : S + T = jConstant M := by
    simpa only [S, T, jConstant, Nat.add_assoc] using (jResidual_series_summable hE).sum_add_tsum_nat_add L
  have hid := jSum_residual_identity M L
  have hpoint : |jResidual M (L + 1) / ((L + 1 : ℕ) : ℝ)| ≤ K / Real.sqrt (L + 1 : ℕ) := by
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) by positivity)]
    calc
      _ ≤ (K * Real.sqrt (L + 1 : ℕ)) / (L + 1 : ℕ) :=
        div_le_div_of_nonneg_right (hE _ (by omega)) (Nat.cast_nonneg _)
      _ = K * (Real.sqrt (L + 1 : ℕ) / (L + 1 : ℕ)) := by ring
      _ = _ := by rw [Real.sqrt_div_self']; ring
  have htail : |T| ≤ 2 * K / Real.sqrt (L + 1 : ℕ) := jResidual_series_tail hK hE (by omega)
  calc
    _ = |jResidual M (L + 1) / ((L + 1 : ℕ) : ℝ) - T| := by
      rw [hid, ← hsplit]
      congr 1
      dsimp [S]
      ring
    _ ≤ |jResidual M (L + 1) / ((L + 1 : ℕ) : ℝ)| + |T| := abs_sub _ _
    _ ≤ K / Real.sqrt (L + 1 : ℕ) + 2 * K / Real.sqrt (L + 1 : ℕ) := add_le_add hpoint htail
    _ = _ := by ring

theorem jResidual_210_bound (n : ℕ) :
    |jResidual 210 n| ≤ (11949 / 10000 : ℝ) * Real.sqrt n := by
  simpa only [jResidual, density_210] using jCount_210_error (Nat.cast_nonneg n)

theorem jConstant_210_summable :
    Summable (fun k : ℕ => jResidual 210 (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))) :=
  jResidual_series_summable (fun n _ => jResidual_210_bound n)

/-- Unconditional harmonic approximation to the manuscript's actual J_210. -/
theorem jSum_210_harmonic_error {N : ℕ} (hN : 1 ≤ N) :
    |jSum 210 (N : ℝ) - (8 / 35 : ℝ) * (harmonic N : ℝ) - jConstant 210| ≤
      (35847 / 10000 : ℝ) / Real.sqrt N := by
  have h := jSum_harmonic_error (by norm_num : (0 : ℝ) ≤ 11949 / 10000)
    (fun n _ => jResidual_210_bound n) hN
  simpa only [density_210, show (3 : ℝ) * (11949 / 10000) = 35847 / 10000 by norm_num] using h

/-- A logarithmic lower bound at every real cutoff, with an explicitly defined
convergent constant. Its identification with eta_210 remains open. -/
theorem jSum_210_lower_log {X : ℝ} (hX : 1 ≤ X) :
    (8 / 35 : ℝ) * Real.log X + jConstant 210 -
      (35847 / 10000 : ℝ) / Real.sqrt ⌊X⌋₊ ≤ jSum 210 X := by
  have hn : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff _).mpr hX
  have h := (abs_le.mp (jSum_210_harmonic_error hn)).1
  have hlog := mul_le_mul_of_nonneg_left (log_le_harmonic_floor X (by linarith))
    (by norm_num : (0 : ℝ) ≤ 8 / 35)
  have heq : jSum 210 (⌊X⌋₊ : ℝ) = jSum 210 X := by simp [jSum]
  rw [heq] at h
  linarith

end BrunTitchmarsh
