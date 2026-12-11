/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/di/b39-dirichlet-divisor-dyadic-difference-n200-upper/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds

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

/-- γ-Free Dyadic Divisor Remainder max_{10≤N≤200} |(D(2N) − 2 D(N)) / N − 2 log 2| · √N ≤ C (`max_{10 <= N <= 200} |(D(2N) - 2*D(N)) / N - 2*log 2| * sqrt(N) <= C  (0.795177... at N = 16)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, 10 ≤ N ∧ N ≤ 200 →
    let D2 : ℝ := (((Finset.Icc 1 (2 * N)).sum (fun n => ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card) : ℕ) : ℝ)
    let D1 : ℝ := (((Finset.Icc 1 N).sum (fun n => ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card) : ℕ) : ℝ)
    |((D2 - 2 * D1) / (N : ℝ)) - 2 * Real.log 2| * Real.sqrt (N : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
open Finset

private def total (n : ℕ) := ((List.range' 1 n).map (fun d => n/d)).sum

private theorem floor_total (n : ℕ) :
    (∑ k ∈ Icc 1 n, ((Icc 1 k).filter (fun d => d ∣ k)).card) = total n := by
  have he (k : ℕ) : (Icc 1 k).filter (fun d => d ∣ k) = k.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,hd⟩,hh⟩
      exact ⟨hh,by omega⟩
    · rintro ⟨hd,hk⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hk), Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd⟩,hd⟩
  have hI : Ioc 0 n = Icc 1 n := by ext; simp; omega
  have hsum : (∑ d ∈ Icc 1 n, n/d) = total n := by
    rw [Nat.Icc_eq_range']
    simp [total]
  simpa only [he, hI, ArithmeticFunction.sigma_zero_apply, hsum] using
    ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div n

private def edge (n : ℕ) (t : ℤ) : ℤ :=
  ((total (2*n) : ℤ) - 2 * total n) * 100000000000000 - 2 * n * t

private def check (n : ℕ) : Bool :=
  let bound : ℤ := 79517744448000^2 * n
  let verify (z : ℤ) := decide (z ^ 2 ≤ bound ∧ (z - 2 * n) ^ 2 ≤ bound)
  match edge n 69314718055994 with
  | .ofNat z => verify (.ofNat z)
  | .negSucc z => verify (.negSucc z)

set_option maxRecDepth 4000 in
private theorem checked : (List.range 191).all (fun i => check (10+i)) = true := by decide +kernel

theorem target_bound : target_pred (0.795177444480) := by
  intro n hn
  obtain ⟨hlo,hhi⟩ := hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hc := List.all_eq_true.mp checked (n-10) (List.mem_range.mpr (by omega))
  rw [show 10+(n-10) = n by omega] at hc
  have hShift : edge n 69314718055994 - 2 * n = edge n 69314718055995 := by unfold edge; ring
  have hs : edge n 69314718055994 ^ 2 ≤ 79517744448000^2 * n ∧
      edge n 69314718055995 ^ 2 ≤ 79517744448000^2 * n := by
    rw [← hShift]
    cases h : edge n 69314718055994 <;> simpa only [check, h, decide_eq_true_eq] using hc
  have edge_le {z : ℤ} (h : z^2 ≤ 79517744448000^2 * (n:ℤ)) :
      |(z:ℝ)| ≤ 79517744448000 * Real.sqrt n := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn'.le]
    exact_mod_cast h
  have hu := (abs_le.mp (edge_le hs.1)).2
  have hl := (abs_le.mp (edge_le hs.2)).1
  unfold edge at hu hl
  push_cast at hu hl
  have hlog₀ : (0.69314718055994 : ℝ) ≤ Real.log 2 := by
    have hr : (0.69314718055994 : ℚ) ≤ CrowdSharpRationalLog.lower 2 20 := by decide +kernel
    convert ((Rat.cast_le (K := ℝ)).2 hr).trans
      (CrowdSharpRationalLog.lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 20) using 1 <;> norm_num
  have hlog₁ : Real.log 2 ≤ (0.69314718055995 : ℝ) := by
    have hr : CrowdSharpRationalLog.upper 2 20 ≤ (0.69314718055995 : ℚ) := by decide +kernel
    convert (CrowdSharpRationalLog.log_le_upper (by norm_num : (1 : ℚ) ≤ 2) 20).trans
      ((Rat.cast_le (K := ℝ)).2 hr) using 1 <;> norm_num
  let A : ℝ := total (2*n) - 2 * (total n : ℝ)
  have hab : |A - 2 * n * Real.log 2| ≤ (0.795177444480) * Real.sqrt n := by
    dsimp [A]
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left hlog₁ hn'.le]
    · linarith [mul_le_mul_of_nonneg_left hlog₀ hn'.le]
  dsimp only
  simp only [floor_total]
  change |A / n - 2 * Real.log 2| * Real.sqrt n ≤ _
  rw [show A / n - 2 * Real.log 2 = (A - 2*n*Real.log 2)/n by field_simp,
    abs_div, abs_of_pos hn', div_mul_eq_mul_div, div_le_iff₀ hn']
  have hh := mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg (n:ℝ))
  nlinarith only [hh, Real.sq_sqrt hn'.le]

end SharpBounds
set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
