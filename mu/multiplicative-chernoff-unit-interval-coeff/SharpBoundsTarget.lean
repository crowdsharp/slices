/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MultiplicativeChernoffUnitIntervalCoeffBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MultiplicativeChernoffUnitIntervalCoeffBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/multiplicative-chernoff-unit-interval-coeff/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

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

/- Analytic monotonicity argument adapted from CrowdSharp record 30244 by albenweeks. -/

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Multiplicative Chernoff Exponent Coefficient on δ ∈ [0, 1] ((1+δ) ln(1+δ) − δ ≥ C · δ²) (`multiplicative-chernoff-unit-interval-coeff`):
    Quadratic lower-bound constant C on the Poisson/multiplicative Chernoff rate function (1+delta) ln(1+delta) - delta over [0, 1]. -/
def MultiplicativeChernoffUnitIntervalCoeffBound (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    C * (δ ^ 2) ≤ (1 + δ) * Real.log (1 + δ) - δ

theorem target_bound : MultiplicativeChernoffUnitIntervalCoeffBound (0.38629436111989061883446) := by
  intro δ hδ hδ1
  rcases hδ.eq_or_lt with h | hδ0
  · rw [← h]
    norm_num
  let f (t : ℝ) := ((1 + t) * Real.log (1 + t) - t) / t ^ 2
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((2 * t - (t + 2) * Real.log (1 + t)) / (t ^ 3)) t := by
    have h1 : 0 < 1 + t := by positivity
    have hi := hasDerivAt_id t
    have hshift := (hasDerivAt_const t (1 : ℝ)).add hi
    have hlog := (Real.hasDerivAt_log h1.ne').comp t hshift
    have htop := (hshift.mul hlog).sub hi
    have hquot := htop.div (hi.pow 2) (pow_ne_zero 2 ht.ne')
    convert hquot using 1
    · rfl
    · simp only [Function.comp_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
        id_eq, zero_add, one_mul, mul_one, Nat.reduceSub, pow_one]
      field_simp [ht.ne', h1.ne']
      ring
  have hanti : AntitoneOn f (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hd t ht).deriv]
      have ht0 : 0 < t := ht
      have hden : 0 < t + 2 := by positivity
      have hlog := (div_le_iff₀ hden).mp (Real.le_log_one_add_of_nonneg (show 0 ≤ t from le_of_lt ht))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hlog]) (by positivity)
  have hnum : (0.38629436111989061883446 : ℝ) ≤ f 1 := by
    norm_num [f]
    have h := logtwo.1
    norm_num at h
    linarith only [h]
  have hbound : (0.38629436111989061883446 : ℝ) ≤ f δ :=
    hnum.trans (hanti hδ0 (by norm_num [Set.mem_Ioi]) hδ1)
  exact (le_div_iff₀ (sq_pos_of_pos hδ0)).mp hbound

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
