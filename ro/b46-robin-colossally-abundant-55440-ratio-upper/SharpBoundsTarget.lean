import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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

/- @donor: coprime-divisor-power-ratio | Computes normalized divisor power sums from arbitrary coprime products and prime powers. -/
section CrowdSharpDonor
namespace CrowdSharpDivisorRatio
open scoped BigOperators

noncomputable def ratio (k n : ℕ) : ℝ :=
  (ArithmeticFunction.sigma k n : ℝ) / (n : ℝ)^k

theorem ratio_mul (k : ℕ) {a b : ℕ} (h : a.Coprime b) :
    ratio k (a*b) = ratio k a * ratio k b := by
  unfold ratio
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul, Nat.cast_mul,
    mul_pow, mul_div_mul_comm]

theorem ratio_prime_pow (k : ℕ) {p e : ℕ} (h : p.Prime) :
    ratio k (p^e) = ((∑ j ∈ Finset.range (e+1), p^(j*k) : ℕ) : ℝ) / ((p^e : ℕ) : ℝ)^k := by
  rw [ratio, ArithmeticFunction.sigma_apply_prime_pow h]

theorem divisor_sum_cast (n : ℕ) :
    (∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n), (d : ℝ)) =
      (ArithmeticFunction.sigma 1 n : ℝ) := by
  have hdiv : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Nat.divisors, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hdiv, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]

example : ratio 1 (3^2) = 13/9 := by
  rw [ratio_prime_pow 1 (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

end CrowdSharpDivisorRatio
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b46-robin-colossally-abundant-55440-ratio-upper/ (exclude .lake/) -/



namespace SharpBounds

/-- Robin Normalized Abundancy Ratio σ(55440) / (55440 · log log 55440) ≤ C (First Colossally Abundant Past 5040) (`sigma(55440) / (55440 * log(log 55440)) <= C  (9/5 -> sharp 1.7512465... < e^gamma)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := (((Nat.divisors 55440).sum id : ℕ) : ℝ) / (55440 * Real.log (Real.log 55440))
  (∑ j ∈ Finset.range 21, (1 : ℕ)) = 21 ∧
  (u ≤ C)

private theorem log55440 : (10.92305663386378 : ℝ) ≤ Real.log 55440 := by
  have h := (CrowdSharpRationalLog.scaled_bounds 15 24
    (q := 3465/2048) (lo := 10.92305663386378) (hi := 10.92305663386380)
    (by norm_num) (by decide +kernel) (by decide +kernel)).1
  convert h using 1 <;> norm_num

private theorem loglog55440 : (2.39087584267482 : ℝ) ≤ Real.log 10.92305663386378 := by
  have h := (CrowdSharpRationalLog.scaled_bounds 3 24
    (q := 10.92305663386378 / 8) (lo := 2.39087584267482) (hi := 2.39087584267484)
    (by norm_num) (by decide +kernel) (by decide +kernel)).1
  convert h using 1 <;> norm_num

theorem target_bound : target_pred (1.751246514888) := by
  unfold target_pred
  refine ⟨by simp, ?_⟩
  have hg : CrowdSharpDivisorRatio.ratio 1 55440 = 232128 / 55440 := by
    rw [show (55440 : ℕ) = 2^4 * 3^2 * 5^1 * 7^1 * 11^1 by decide,
      CrowdSharpDivisorRatio.ratio_mul 1 (by decide : (2^4 * 3^2 * 5^1 * 7^1 : ℕ).Coprime (11^1)),
      CrowdSharpDivisorRatio.ratio_mul 1 (by decide : (2^4 * 3^2 * 5^1 : ℕ).Coprime (7^1)),
      CrowdSharpDivisorRatio.ratio_mul 1 (by decide : (2^4 * 3^2 : ℕ).Coprime (5^1)),
      CrowdSharpDivisorRatio.ratio_mul 1 (by decide : (2^4 : ℕ).Coprime (3^2)),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 2),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 3),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 5),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 7),
      CrowdSharpDivisorRatio.ratio_prime_pow 1 (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have hsum : ArithmeticFunction.sigma 1 55440 = 232128 := by
    unfold CrowdSharpDivisorRatio.ratio at hg
    norm_num only [pow_one, Nat.cast_ofNat] at hg
    have he : (ArithmeticFunction.sigma 1 55440 : ℝ) = (232128 : ℝ) := by
      linarith only [hg]
    apply Nat.cast_inj (R := ℝ) |>.mp
    exact he
  have hd : (Nat.divisors 55440).sum id = ArithmeticFunction.sigma 1 55440 := by
    simpa only [id_eq] using (ArithmeticFunction.sigma_one_apply 55440).symm
  rw [hd, hsum]
  have h := loglog55440.trans (Real.log_le_log (by norm_num) log55440)
  apply (div_le_iff₀ (mul_pos (by norm_num) (by linarith only [h]))).2
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
