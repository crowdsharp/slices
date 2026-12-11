import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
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

/- @donor: power-logarithm-normalization | Normalizes exact positive-data bounds by powers of log using symbolic powers of 2 and 5. -/
section CrowdSharpDonor
namespace CrowdSharpLogNormalization

theorem log_two_five_lower (i j : ℕ) :
    (i : ℝ) * 0.6931471803 + (j : ℝ) * 1.6094379123 ≤
      Real.log ((2 : ℝ)^i * (5 : ℝ)^j) := by
  have h2 : (2 : ℝ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : (5 : ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Real.log_mul h2 h5, Real.log_pow, Real.log_pow]
  exact add_le_add
    (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg i))
    (mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le (Nat.cast_nonneg j))

theorem powerLogBound (count C x lower : ℝ) (k : ℕ)
    (hc : 0 ≤ C) (hx : 0 ≤ x) (hl : 0 ≤ lower) (hlog : lower ≤ Real.log x)
    (h : count ≤ C * (x * lower^k)) : count ≤ C * (x * (Real.log x)^k) :=
  h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog k) hx) hc)

example : (4.605170185 : ℝ) ≤ Real.log 100 := by
  have h := log_two_five_lower 2 2
  norm_num at h ⊢
  linarith only [h]

end CrowdSharpLogNormalization
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b39-ramanujan-divisor-square-sum-n200-upper/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Ramanujan Sum-of-Squared-Divisors Ratio (∑_{n=1}^{200} d(n)²) / (200 (log 200)³) ≤ C (`(sum_{n=1}^{200} d(n)^2) / (200 * (log 200)^3) <= C  (0.277473... vs asymptotic 1/pi^2 = 0.101321...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 200).sum (fun n => (((Finset.Icc 1 n).filter (fun d => d ∣ n)).card) ^ 2) : ℕ) : ℝ)) ≤ C * (200 * (Real.log 200) ^ 3)

private def divisorCount (n : ℕ) : ℕ :=
  ((List.range' 1 n).filter (fun d => decide (d ∣ n))).length

private theorem divisorCount_eq (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card = divisorCount n := by
  rw [← List.toFinset_range'_1_1, List.filter_toFinset]
  apply List.toFinset_card_of_nodup
  exact List.Nodup.filter _ (List.nodup_range' 1)

set_option maxRecDepth 4096 in
theorem sum_squares_200 : (∑ n ∈ Finset.Icc 1 200,
    ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card ^ 2) = 8254 := by
  simp only [divisorCount_eq]
  have h : ((List.range' 1 200).map (fun n => divisorCount n ^ 2)).sum = 8254 := by
    decide +kernel
  rw [Nat.Icc_eq_range']
  change (Multiset.map (fun n => divisorCount n ^ 2)
    (↑(List.range' 1 200) : Multiset ℕ)).sum = 8254
  simpa using h

theorem target_bound : target_pred (0.277472893220) := by
  unfold target_pred
  rw [sum_squares_200]
  have hl : ((5.29831736654802 : ℝ)) ≤ Real.log 200 := by
    have h := (CrowdSharpRationalLog.scaled_bounds 7 20
      (q := 25/16) (lo := 5.29831736654802) (hi := 5.29831736654805)
      (by norm_num) (by decide +kernel) (by decide +kernel)).1
    convert h using 1 <;> norm_num
  exact CrowdSharpLogNormalization.powerLogBound _ _ 200 5.29831736654802 3
    (by norm_num) (by norm_num) (by norm_num) hl (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
