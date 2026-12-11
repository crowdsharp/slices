/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/catalan-constant-g-width/ (or sharded slices/ca/catalan-constant-g-width/; exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Catalan's constant `G = ∑' n, (-1)^n / (2n + 1)²`
    lies in a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def CatalanConstantGWidthBound (W : ℝ) : Prop :=
  ∃ (lo hi : ℚ),
    (lo : ℝ) ≤ (∑' n : ℕ, ((-1 : ℝ) ^ n) / ((2 * n + 1 : ℝ) ^ 2)) ∧
    (∑' n : ℕ, ((-1 : ℝ) ^ n) / ((2 * n + 1 : ℝ) ^ 2)) ≤ (hi : ℝ) ∧
    (hi : ℝ) - (lo : ℝ) ≤ W

open MeasureTheory Set

noncomputable section

private def weight (x : ℝ) : ℝ := x * Real.exp (-x)

private def kernel (k n : ℕ) (x : ℝ) : ℝ :=
  weight x * (Real.exp (-2 * x)) ^ n * (1 - Real.exp (-2 * x)) ^ k

/-- The kth iterated difference of the reciprocal-square sequence as a positive moment. -/
private def moment (k n : ℕ) : ℝ := ∫ x in Ioi (0 : ℝ), kernel k n x

private theorem exp_bounds {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    0 ≤ Real.exp (-2 * x) ∧ Real.exp (-2 * x) ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hx])⟩

private theorem kernel_nonneg (k n : ℕ) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    0 ≤ kernel k n x := by
  have hx0 := (mem_Ioi.mp hx).le
  have ht : 0 ≤ 1 - Real.exp (-2 * x) := sub_nonneg.mpr (exp_bounds hx).2
  unfold kernel weight
  positivity

private theorem kernel_le_initial (k n : ℕ) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    kernel k n x ≤ kernel 0 n x := by
  obtain ⟨ht0, ht1⟩ := exp_bounds hx
  have hx0 := (mem_Ioi.mp hx).le
  simp only [kernel, pow_zero, mul_one]
  exact mul_le_of_le_one_right (by unfold weight; positivity)
    (pow_le_one₀ (sub_nonneg.mpr ht1) (by linarith))

private theorem kernel_integrable (k n : ℕ) : IntegrableOn (kernel k n) (Ioi (0 : ℝ)) := by
  have hweight : IntegrableOn weight (Ioi (0 : ℝ)) := by
    unfold weight
    simpa only [Real.rpow_one, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 1)
        (by norm_num) (by norm_num) (by norm_num)
  refine hweight.mono' ?_ ?_
  · unfold kernel weight
    fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun x hx => by
      have ht := exp_bounds hx
      have hx0 := (mem_Ioi.mp hx).le
      rw [Real.norm_of_nonneg (kernel_nonneg k n hx)]
      refine (kernel_le_initial k n hx).trans ?_
      simp only [kernel, pow_zero, mul_one]
      exact mul_le_of_le_one_right (by unfold weight; positivity) (pow_le_one₀ ht.1 ht.2)

private theorem moment_zero (n : ℕ) : moment 0 n = 1 / (2 * n + 1 : ℝ) ^ 2 := by
  have hgamma : Real.Gamma 2 = 1 := by simp
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2 * n + 1)
    (by norm_num) (by positivity)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
  simp only [Real.rpow_one, Real.rpow_two,
    hgamma, mul_one, div_pow, one_pow] at h
  unfold moment
  calc
    (∫ x in Ioi (0 : ℝ), kernel 0 n x) =
        ∫ x in Ioi (0 : ℝ), x * Real.exp (-((2 * (n : ℝ) + 1) * x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp only [kernel, weight, pow_zero, mul_one, ← Real.exp_nat_mul]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = _ := h

private theorem moment_succ (k n : ℕ) : moment (k + 1) n = moment k n - moment k (n + 1) := by
  unfold moment
  rw [← integral_sub (kernel_integrable k n) (kernel_integrable k (n + 1))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [kernel, pow_succ]
  ring

private theorem moment_nonneg (k n : ℕ) : 0 ≤ moment k n :=
  setIntegral_nonneg measurableSet_Ioi fun _ hx => kernel_nonneg k n hx

private theorem moment_le_initial (k n : ℕ) : moment k n ≤ moment 0 n :=
  setIntegral_mono_on (kernel_integrable k n) (kernel_integrable 0 n) measurableSet_Ioi
    fun _ hx => kernel_le_initial k n hx

private theorem moment_summable (k : ℕ) : Summable (moment k) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  refine Summable.of_nonneg_of_le (moment_nonneg k) (fun n => ?_) h
  apply (moment_le_initial k n).trans
  rw [moment_zero, Nat.cast_add, Nat.cast_one]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private def alternatingMoment (k : ℕ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * moment k n

private theorem alternatingMoment_bounds (k : ℕ) :
    0 ≤ alternatingMoment k ∧ alternatingMoment k ≤ 1 := by
  have hanti : Antitone (moment k) := antitone_nat_of_succ_le fun n => by
    exact sub_nonneg.mp (by simpa only [moment_succ] using moment_nonneg (k+1) n)
  have ht := (moment_summable k).tendsto_alternating_series_tsum
  have hlo := hanti.alternating_series_le_tendsto ht 0
  have hhi := hanti.tendsto_le_alternating_series ht 0
  have hinit := moment_le_initial k 0
  rw [moment_zero] at hinit
  norm_num at hlo hhi hinit
  exact ⟨hlo, hhi.trans hinit⟩

/-- One Euler transformation step. -/
private theorem alternatingMoment_succ (k : ℕ) :
    alternatingMoment k = (moment k 0 + alternatingMoment (k + 1)) / 2 := by
  let f : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * moment k n
  let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * moment k (n + 1)
  have hf : Summable f := (moment_summable k).alternating
  have hg : Summable g := ((summable_nat_add_iff 1).mpr (moment_summable k)).alternating
  have hshift : (∑' n : ℕ, f (n + 1)) = -(∑' n : ℕ, g n) := by
    rw [← tsum_neg]
    exact tsum_congr fun n => by simp [f, g, pow_succ]
  have hhead := hf.tsum_eq_zero_add
  rw [hshift, show f 0 = moment k 0 by simp [f]] at hhead
  have hstep : alternatingMoment (k + 1) = (∑' n : ℕ, f n) - (∑' n : ℕ, g n) := by
    rw [← hf.tsum_sub hg]
    apply tsum_congr
    intro n
    rw [moment_succ]
    dsimp [f, g]
    ring
  change (∑' n : ℕ, f n) = _
  linarith only [hstep, hhead]

private def nextRow (row : List ℚ) : List ℚ := row.zipWith (· - ·) row.tail

private def estimate : ℕ → List ℚ → ℚ
  | 0, _ => 0
  | k + 1, row => (row.headD 0 + estimate k (nextRow row)) / 2

/-- The rational difference table underestimates the alternating series, with error at most 2⁻ᵏ. -/
private theorem estimate_bounds (k j : ℕ) (row : List ℚ) (hlen : k ≤ row.length)
    (hrow : ∀ i : ℕ, ∀ hi : i < row.length, (row[i] : ℝ) = moment j i) :
    (estimate k row : ℝ) ≤ alternatingMoment j ∧
      alternatingMoment j ≤ (estimate k row : ℝ) + (1 / 2) ^ k := by
  induction k generalizing j row with
  | zero => simpa [estimate] using alternatingMoment_bounds j
  | succ k ih =>
    have hnextLen : (nextRow row).length = row.length - 1 := by
      simp only [nextRow, List.length_zipWith, List.length_tail, min_eq_right (Nat.sub_le _ _)]
    have hnext : ∀ i : ℕ, ∀ hi : i < (nextRow row).length,
        ((nextRow row)[i] : ℝ) = moment (j + 1) i := by
      intro i hi
      simp only [nextRow, List.getElem_zipWith, List.getElem_tail, Rat.cast_sub, hrow, moment_succ]
    have hhead : (row.headD 0 : ℝ) = moment j 0 := by
      cases row with
      | nil => simp at hlen
      | cons a tail => exact hrow 0 (by simp)
    obtain ⟨hlo, hhi⟩ := ih (j + 1) (nextRow row) (by omega) hnext
    rw [estimate, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, hhead, alternatingMoment_succ,
      pow_succ]
    constructor <;> linarith only [hlo, hhi]

private def initialRow : List ℚ := List.ofFn fun i : Fin 48 => 1 / (2 * (i.val : ℚ) + 1) ^ 2

private def lower : ℚ := 915965594177217 / 1000000000000000
private def upper : ℚ := 915965594177222 / 1000000000000000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem rational_certificate :
    lower ≤ estimate 48 initialRow ∧
      estimate 48 initialRow + (1 / 2) ^ 48 ≤ upper := by decide +kernel

theorem target_bound : CatalanConstantGWidthBound (1 / 200000000000000) := by
  have hrow : ∀ i : ℕ, ∀ hi : i < initialRow.length, (initialRow[i] : ℝ) = moment 0 i := by
    intro i hi
    unfold initialRow at hi ⊢
    rw [List.getElem_ofFn, moment_zero]
    push_cast
    rfl
  have hlen : 48 ≤ initialRow.length := by simp [initialRow]
  have h := estimate_bounds 48 0 initialRow hlen hrow
  have hlo : (lower : ℝ) ≤ (estimate 48 initialRow : ℝ) := by
    exact_mod_cast rational_certificate.1
  have hhi : (estimate 48 initialRow : ℝ) + (1 / 2) ^ 48 ≤ (upper : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr rational_certificate.2
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using hc
  have hvalue : alternatingMoment 0 = ∑' n : ℕ, ((-1 : ℝ) ^ n) / ((2 * n + 1 : ℝ) ^ 2) := by
    unfold alternatingMoment
    apply tsum_congr
    intro n
    rw [moment_zero, mul_one_div]
  rw [CatalanConstantGWidthBound, ← hvalue]
  exact ⟨lower, upper, hlo.trans h.1, h.2.trans hhi, by norm_num [lower, upper]⟩

end
end SharpBounds

#print axioms SharpBounds.target_bound
