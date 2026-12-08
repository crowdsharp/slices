/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/di/b39-dirichlet-divisor-dyadic-difference-n200-upper/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

private def total (n : ℕ) := ∑ d ∈ Icc 1 n, n/d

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
  simpa only [he, hI, ArithmeticFunction.sigma_zero_apply, total] using
    ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div n

private def edge (n : ℕ) (t : ℤ) : ℤ :=
  ((total (2*n) : ℤ) - 2 * total n) * 10000000000 - 2 * n * t

private def check (n : ℕ) : Bool :=
  let bound : ℤ := 7951774500^2 * n
  decide (edge n 6931471803 ^ 2 ≤ bound ∧ edge n 6931471808 ^ 2 ≤ bound)

set_option maxRecDepth 4000 in
private theorem checked : (List.range 191).all (fun i => check (10+i)) = true := by decide +kernel

theorem target_bound : target_pred (79517745/100000000) := by
  intro n hn
  obtain ⟨hlo,hhi⟩ := hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hc := List.all_eq_true.mp checked (n-10) (List.mem_range.mpr (by omega))
  rw [show 10+(n-10) = n by omega] at hc
  simp only [check, decide_eq_true_eq] at hc
  have edge_le {z : ℤ} (h : z^2 ≤ 7951774500^2 * (n:ℤ)) :
      |(z:ℝ)| ≤ 7951774500 * Real.sqrt n := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn'.le]
    exact_mod_cast h
  have hu := (abs_le.mp (edge_le hc.1)).2
  have hl := (abs_le.mp (edge_le hc.2)).1
  unfold edge at hu hl
  push_cast at hu hl
  let A : ℝ := total (2*n) - 2 * (total n : ℝ)
  have hab : |A - 2 * n * Real.log 2| ≤ (79517745/100000000) * Real.sqrt n := by
    dsimp [A]
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'.le]
    · linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'.le]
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
