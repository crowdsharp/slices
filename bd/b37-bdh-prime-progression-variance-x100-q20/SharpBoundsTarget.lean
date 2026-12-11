/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bd/b37-bdh-prime-progression-variance-x100-q20/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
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

open Classical

namespace SharpBounds

/-- Normalized Barban–Davenport–Halberstam Variance (1/(100 log 100)) ∑_{q≤20} ∑_{(a,q)=1} (π(100;q,a) − π(100)/φ(q))² ≤ C (`(sum_{q=1}^{20} sum_{(a,q)=1} (pi(100; q, a) - pi(100)/phi(q))^2) / (100 * log 100) <= C  (0.185465...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 20).sum (fun q => (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).sum (fun a => ((((Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) - (((Finset.Icc 2 100).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)) ^ 2))))) ≤ C * (100 * Real.log 100)

end SharpBounds

namespace SharpBounds

private def varianceRat : ℚ :=
  ∑ q ∈ Finset.Icc 1 20, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
    (((((Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℕ) : ℚ) -
      (((Finset.Icc 2 100).filter Nat.Prime).card : ℚ) / (Nat.totient q : ℚ)) ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem varianceRat_eq : varianceRat = 12299 / 144 := by
  decide +kernel

theorem target_bound : target_pred 0.185464855311 := by
  have hv := congrArg (fun q : ℚ => (q : ℝ)) varianceRat_eq
  unfold varianceRat at hv
  push_cast at hv
  unfold target_pred
  rw [hv]
  have hl : ((4.60517018598808 : ℝ)) ≤ Real.log 100 := by
    have h := (CrowdSharpRationalLog.scaled_bounds 6 20
      (q := 25/16) (lo := 4.60517018598808) (hi := 4.60517018598810)
      (by norm_num) (by decide +kernel) (by decide +kernel)).1
    convert h using 1 <;> norm_num
  calc
    (12299 / 144 : ℝ) ≤ 0.185464855311 * (100 * 4.60517018598808) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (by norm_num)) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
