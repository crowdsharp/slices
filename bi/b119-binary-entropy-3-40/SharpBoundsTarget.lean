/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b119-binary-entropy-3-40/ (exclude .lake/) -/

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

private theorem la : (2.59026716544582661145721046066 : ℝ) ≤ Real.log (40/3 : ℝ) ∧
    Real.log (40/3 : ℝ) ≤ (2.59026716544582661145721046069 : ℝ) := by
  have h := CrowdSharpRationalLog.scaled_bounds 3 36 (q := 5/3)
    (lo := 2.59026716544582661145721046066) (hi := 2.59026716544582661145721046069) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert h using 2 <;> norm_num

private theorem lb : (0.07796154146971185848436002655 : ℝ) ≤ Real.log (40/37 : ℝ) ∧
    Real.log (40/37 : ℝ) ≤ (0.07796154146971185848436002658 : ℝ) := by
  have h := CrowdSharpRationalLog.scaled_bounds 0 36 (q := 40/37)
    (lo := 0.07796154146971185848436002655) (hi := 0.07796154146971185848436002658) (by norm_num) (by decide +kernel) (by decide +kernel)
  convert h using 2 <;> norm_num

namespace SharpBounds

/-- Shannon Binary Entropy H₂(3/40) ≥ C (≈ 0.3843 bits) (Exact Shannon binary entropy at p = 3/40 = 0.075). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((3 : ℝ) / 40) * (Real.log ((3 : ℝ) / 40) / Real.log 2) +
    (((37 : ℝ) / 40) * (Real.log ((37 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (0.38431154412649708604282) := by
  unfold target_pred
  have hlog (a b : ℝ) (h : a = b⁻¹) : Real.log a = -Real.log b := by rw [h, Real.log_inv]
  rw [hlog (3/40) (40/3) (by norm_num), hlog (37/40) (40/37) (by norm_num)]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show -((3/40 : ℝ) * (-Real.log (40/3) / Real.log 2) +
     (37/40 : ℝ) * (-Real.log (40/37) / Real.log 2)) =
      ((3/40 : ℝ)*Real.log (40/3)+(37/40 : ℝ)*Real.log (40/37))/Real.log 2 by ring]
  apply (le_div_iff₀ hpos).2
  linarith only [la.1, lb.1, logtwo.2]

example : target_pred ((19215577206324854302141 : ℝ) / 50000000000000000000000) := by
  convert target_bound using 1 <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
