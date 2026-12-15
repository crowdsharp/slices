/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under on/b67-onsager-2d-ising-tc/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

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

private theorem log_lower_argument :
    (5508584918872143907703808281 / 6250000000000000000000000000 : ℝ) ≤ Real.log (12071067811865475244008443621 / 5000000000000000000000000000 : ℝ) ∧
    Real.log (12071067811865475244008443621 / 5000000000000000000000000000 : ℝ) ≤ (88137358701954302523260932499 / 100000000000000000000000000000 : ℝ) := by
  have h := CrowdSharpRationalLog.scaled_bounds 0 47 (q := 12071067811865475244008443621 / 5000000000000000000000000000)
    (lo := 5508584918872143907703808281 / 6250000000000000000000000000) (hi := 88137358701954302523260932499 / 100000000000000000000000000000) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert h using 2 <;> norm_num

private theorem log_upper_argument :
    (35254943480781721009304373 / 40000000000000000000000000 : ℝ) ≤ Real.log (24142135623730950488016887243 / 10000000000000000000000000000 : ℝ) ∧
    Real.log (24142135623730950488016887243 / 10000000000000000000000000000 : ℝ) ≤ (88137358701954302523260932503 / 100000000000000000000000000000 : ℝ) := by
  have h := CrowdSharpRationalLog.scaled_bounds 0 47 (q := 24142135623730950488016887243 / 10000000000000000000000000000)
    (lo := 35254943480781721009304373 / 40000000000000000000000000) (hi := 88137358701954302523260932503 / 100000000000000000000000000000) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert h using 2 <;> norm_num

private theorem temperature_log :
    (5508584918872143907703808281 / 6250000000000000000000000000 : ℝ) ≤ Real.log (1 + Real.sqrt (2 : ℝ)) ∧
    Real.log (1 + Real.sqrt (2 : ℝ)) ≤ (88137358701954302523260932503 / 100000000000000000000000000000 : ℝ) := by
  have hl : (7071067811865475244008443621 / 5000000000000000000000000000 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 2 ≤ (14142135623730950488016887243 / 10000000000000000000000000000 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  refine ⟨log_lower_argument.1.trans ?_, le_trans ?_ log_upper_argument.2⟩
  · apply (Real.log_le_log_iff (by norm_num) (by positivity)).2
    linarith only [hl]
  · apply (Real.log_le_log_iff (by positivity) (by norm_num)).2
    linarith only [hu]

namespace SharpBounds

/-- Onsager's exact 2D Ising critical temperature `2 / log(1 + √2) ≥ C` (`≈ 2.269185`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℝ := 1 + Real.sqrt 2
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (C ≤ 2 / Real.log k)

theorem target_bound : target_pred (226918531421302196811449 / 100000000000000000000000) := by
  refine ⟨by simp, ?_⟩
  change (226918531421302196811449 / 100000000000000000000000 : ℝ) ≤ 2 / Real.log (1 + Real.sqrt (2 : ℝ))
  have hpos : 0 < Real.log (1 + Real.sqrt (2 : ℝ)) :=
    Real.log_pos (lt_add_of_pos_right 1 (Real.sqrt_pos.2 (by norm_num)))
  apply (le_div_iff₀ hpos).2
  have h := mul_le_mul_of_nonneg_left temperature_log.2 (by norm_num : (0 : ℝ) ≤ 226918531421302196811449 / 100000000000000000000000)
  exact h.trans (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
