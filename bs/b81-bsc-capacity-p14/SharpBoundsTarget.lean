/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bs/b81-bsc-capacity-p14/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- @donor: rational-scaled-log-enclosure | Two-sided rational bounds for logarithms via the atanh series and powers of two. -/
section CrowdSharpDonor
namespace CrowdSharpRationalLog

/-- The first `terms` terms of the atanh expansion of the logarithm. -/
def lower (q : ℚ) (terms : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range terms, ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)

/-- The lower sum plus a geometric majorant of the remaining terms. -/
def upper (q : ℚ) (terms : ℕ) : ℚ :=
  lower q terms + 2 * ((q - 1) / (q + 1)) ^ (2 * terms + 1) /
    (1 - ((q - 1) / (q + 1)) ^ 2)

private theorem transform {q : ℚ} (hq : 1 ≤ q) :
    let z : ℝ := ((q : ℝ) - 1) / ((q : ℝ) + 1)
    0 ≤ z ∧ z < 1 ∧ (1 + z) / (1 - z) = (q : ℝ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).2 (by linarith), ?_⟩
  field_simp
  ring

theorem lower_le_log {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    (lower q terms : ℝ) ≤ Real.log (q : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.sum_range_le_log_div hz₀ hz₁ terms
  rw [ratio] at h
  unfold lower
  push_cast
  linarith only [h]

theorem log_le_upper {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    Real.log (q : ℝ) ≤ (upper q terms : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.log_div_le_sum_range_add hz₀ hz₁ terms
  rw [ratio] at h
  unfold upper lower
  push_cast
  rw [mul_div_assoc]
  linarith only [h]

theorem scaled_bounds (k terms : ℕ) {q lo hi : ℚ} (hq : 1 ≤ q)
    (hlo : lo ≤ k * lower 2 terms + lower q terms)
    (hhi : k * upper 2 terms + upper q terms ≤ hi) :
    (lo : ℝ) ≤ Real.log ((2 : ℝ) ^ k * q) ∧ Real.log ((2 : ℝ) ^ k * q) ≤ hi := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq)
  rw [Real.log_mul (by positivity) hq₀.ne', Real.log_pow]
  have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
  have hhi' := (Rat.cast_le (K := ℝ)).2 hhi
  push_cast at hlo' hhi'
  have h₂ : (1 : ℚ) ≤ 2 := by norm_num
  exact ⟨hlo'.trans (add_le_add
      (mul_le_mul_of_nonneg_left (lower_le_log h₂ terms) (Nat.cast_nonneg k))
      (lower_le_log hq terms)),
    (add_le_add (mul_le_mul_of_nonneg_left (log_le_upper h₂ terms) (Nat.cast_nonneg k))
      (log_le_upper hq terms)).trans hhi'⟩

example : (0.69314718055994 : ℝ) ≤ Real.log 2 := by
  have h : (69314718055994 / 10^14 : ℚ) ≤ lower 2 18 := by decide +kernel
  have h' := ((Rat.cast_le (K := ℝ)).2 h).trans
    (lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 18)
  norm_num at h' ⊢
  exact h'

end CrowdSharpRationalLog
end CrowdSharpDonor
/- @end_donor -/

private theorem logtwo : (0.69314718055994530941723212144 : ℝ) ≤ Real.log (2/1 : ℝ) ∧
    Real.log (2/1 : ℝ) ≤ (0.69314718055994530941723212147 : ℝ) := by
  have h := CrowdSharpRationalLog.scaled_bounds 1 36 (q := 1/1)
    (lo := 0.69314718055994530941723212144) (hi := 0.69314718055994530941723212147) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert h using 2 <;> norm_num

private theorem logthreehalves : (0.40546510810816438197801311545 : ℝ) ≤ Real.log (3/2 : ℝ) ∧
    Real.log (3/2 : ℝ) ≤ (0.40546510810816438197801311548 : ℝ) := by
  have h := CrowdSharpRationalLog.scaled_bounds 0 36 (q := 3/2)
    (lo := 0.40546510810816438197801311545) (hi := 0.40546510810816438197801311548) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert h using 2 <;> norm_num

private theorem bsc_capacity_form :
    1 + (1/4 : ℝ) * (Real.log (1/4) / Real.log 2) +
      (3/4 : ℝ) * (Real.log (3/4) / Real.log 2) =
    (((3/4 : ℝ) * Real.log (3/2)) - ((1/4 : ℝ) * Real.log 2))/Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show (1/4 : ℝ) = ((2 : ℝ)^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  have h : Real.log (3/4 : ℝ) = Real.log (3/2 : ℝ)-Real.log 2 := by
    rw [show (3/4 : ℝ) = ((3/2 : ℝ)/2) by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [h]
  field_simp [hlog.ne']
  ring

namespace SharpBounds

/-- Shannon BSC capacity at `p = 1/4`: `1 + (1/4)*(log (1/4) / log 2) + (3/4)*(log (3/4) / log 2) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let cap : ℝ := 1 + (1 / 4) * (Real.log (1 / 4) / Real.log 2) + (3 / 4) * (Real.log (3 / 4) / Real.log 2)
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (C ≤ cap)

theorem target_bound : target_pred (0.18872187554086713609030) := by
  refine ⟨by simp, ?_⟩
  change (0.18872187554086713609030 : ℝ) ≤ 1 + (1/4 : ℝ) * (Real.log (1/4) / Real.log 2) +
    (3/4 : ℝ) * (Real.log (3/4) / Real.log 2)
  rw [bsc_capacity_form]
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  have h₂ := logtwo.2
  norm_num at h₂
  linarith only [logthreehalves.1, h₂]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
