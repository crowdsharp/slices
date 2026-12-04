import Goldbach.ReverseRankin

/-! Finite logarithmic bounds and outward-rounded certificates for the
Reverse-Rankin branch. Prime-distribution and exp-evaluator bounds remain
explicit premises; no output of the Python evaluator is assumed valid. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem one_le_rankinFactor {p : ℕ} (hp : 3 ≤ p) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ rankinFactor p σ := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have he := Real.one_le_rpow hpR hσ
  unfold rankinFactor
  have hn := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr he))
    (Nat.cast_nonneg p)
  linarith

theorem rankinLog_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ rankinLog P σ :=
  Finset.sum_nonneg (fun p hp => Real.log_nonneg (one_le_rankinFactor (hP p hp) hσ))

/-- Increasing sigma increases every logarithmic factor. No sign condition on
sigma itself is needed when all support elements are at least 3. -/
theorem rankinLog_mono_exponent {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {σ τ : ℝ} (hστ : σ ≤ τ) : rankinLog P σ ≤ rankinLog P τ := by
  apply Finset.sum_le_sum
  intro p hp
  apply Real.log_le_log (rankinFactor_pos (hP p hp) σ)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from le_trans (by decide) (hP p hp))
  have he := Real.rpow_le_rpow_of_exponent_le hpR hστ
  unfold rankinFactor
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right he 1) (by norm_num)) (Nat.cast_nonneg p)) 1

theorem rankinLog_mono_set {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (hQ : ∀ p ∈ Q, 3 ≤ p) {σ : ℝ} (hσ : 0 ≤ σ) :
    rankinLog P σ ≤ rankinLog Q σ :=
  Finset.sum_le_sum_of_subset_of_nonneg hPQ
    (fun p hp _ => Real.log_nonneg (one_le_rankinFactor (hQ p hp) hσ))

/-- A larger support and smaller z give a safe upper corner for fixed alpha. -/
theorem rankinLog_corner_bound {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (hQ : ∀ p ∈ Q, 3 ≤ p) {zlo z α : ℝ} (hzlo : 1 < zlo)
    (hz : zlo ≤ z) (hα : 0 ≤ α) :
    rankinLog P (α/Real.log z) ≤ rankinLog Q (α/Real.log zlo) := by
  have hzlo0 : 0 < zlo := by linarith
  have hl := Real.log_pos hzlo
  have hlog := Real.log_le_log hzlo0 hz
  have he := div_le_div_of_nonneg_left hα hl hlog
  exact (rankinLog_mono_exponent (fun p hp => hQ p (hPQ hp)) he).trans
    (rankinLog_mono_set hPQ hQ (div_nonneg hα hl.le))

/-- Removing the logarithm gives a finite prime-moment majorant. -/
theorem rankinLog_le_linear {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) (σ : ℝ) :
    rankinLog P σ ≤ ∑ p ∈ P, 2*((p : ℝ)^σ-1)/(p : ℝ) := by
  apply Finset.sum_le_sum
  intro p hp
  have he := Real.log_le_sub_one_of_pos (rankinFactor_pos (hP p hp) σ)
  simpa only [rankinFactor, add_sub_cancel_left] using he

/-- Exact small-prime terms can be separated from an analytically bounded tail. -/
theorem rankinLog_split {P S : Finset ℕ} (hS : S ⊆ P) (σ : ℝ) :
    rankinLog P σ = rankinLog S σ + rankinLog (P \ S) σ := by
  unfold rankinLog
  rw [add_comm]
  exact (Finset.sum_sdiff hS).symm

theorem rankinLog_split_bound {P S : Finset ℕ} (hS : S ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {σ A B : ℝ} (hA : rankinLog S σ ≤ A)
    (hB : (∑ p ∈ P \ S, 2*((p : ℝ)^σ-1)/(p : ℝ)) ≤ B) :
    rankinLog P σ ≤ A+B := by
  rw [rankinLog_split hS]
  exact add_le_add hA ((rankinLog_le_linear
    (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) σ).trans hB)

/-- The integer subtraction used by the Rankin branch is sound whenever its
exponent and exponential upper endpoints have been certified. -/
theorem rounded_rankin_candidate {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {z α u W C E : ℝ} (hz : 1 < z) (hα : 0 ≤ α) (hW : z^u ≤ W)
    (hC : rankinLog P (α/Real.log z) ≤ C) (hE : C-α*u ≤ E)
    {s H : ℤ} (hs : 0 < s) (hH : Real.exp E ≤ (H : ℝ)/(s : ℝ)) :
    ((s-H : ℤ) : ℝ)/(s : ℝ) ≤ normalizedJ P W := by
  have hr := rankin_kernel_candidate hP hz hα hW hC
  have he := (Real.exp_le_exp.mpr hE).trans hH
  have hsR : (s : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hs)
  push_cast
  rw [sub_div, div_self hsR]
  linarith

/-- A strictly positive rounded margin also certifies the reciprocal. -/
theorem rounded_rankin_inverse {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {z α u W C E : ℝ} (hz : 1 < z) (hα : 0 ≤ α) (hW : z^u ≤ W)
    (hC : rankinLog P (α/Real.log z) ≤ C) (hE : C-α*u ≤ E)
    {s H : ℤ} (hs : 0 < s) (hH : Real.exp E ≤ (H : ℝ)/(s : ℝ)) (hmargin : H < s) :
    0 < normalizedJ P W ∧
      1/normalizedJ P W ≤ (s : ℝ)/((s-H : ℤ) : ℝ) := by
  have hlo := rounded_rankin_candidate hP hz hα hW hC hE hs hH
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hmR : (0 : ℝ) < ((s-H : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hmargin
  have hpos := div_pos hmR hsR
  refine ⟨hpos.trans_le hlo, ?_⟩
  simpa only [one_div_div] using one_div_le_one_div_of_le hpos hlo

end LogDP

namespace ArithmeticSupports

/-- Reverse-Rankin for the actual arithmetic squarefree divisor sum. -/
theorem divisor_reverse_rankin {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, 3 ≤ p) {W σ : ℝ} (hW : 0 < W) (hσ : 0 ≤ σ) :
    1-W^(-σ)*LogDP.rankinProduct P σ ≤ LogDP.sieveDensity P * J P W := by
  have hr := LogDP.reverse_rankin hP hW hσ
  simpa only [LogDP.normalizedJ, supportSum_eq_divisorSum hprime, J] using hr

end ArithmeticSupports
end Goldbach
