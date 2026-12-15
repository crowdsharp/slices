import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/- The binary divisor estimate reuses LeanClassics.DivisorProblem and
   HardyOmegaFC.DivisorDirichlet from the dirichlet-divisor-lean project.
   The ternary count, endpoint corrections and error estimates are proved below. -/


/-!
# Dirichlet's divisor problem: `∑_{n ≤ N} d(n) = N log N + (2γ − 1) N + O(√N)`

`abs_sum_sigma_zero_sub_le`: for `N ≥ 1`,
`|∑_{1 ≤ n ≤ N} d(n) − N log N − (2γ − 1) N| ≤ 10 √N`, where `d = σ₀` counts divisors and `γ` is
Mathlib's `eulerMascheroniConstant`.

Proof. Mathlib's `sum_Ioc_sigma0_eq_sum_div` gives `∑ d(n) = ∑_{a ≤ N} ⌊N/a⌋`. The hyperbola
identity (`hyperbola`) gives `∑_{a ≤ N} ⌊N/a⌋ = 2 ∑_{a ≤ M} ⌊N/a⌋ − M²` with `M = ⌊√N⌋`. Then
`∑_{a ≤ M} ⌊N/a⌋ = N H_M − O(M)` (`floor_sum`) and `0 ≤ H_M − log M − γ ≤ 1/M`
(`harmonic_approx`, from Mathlib's bounds on `eulerMascheroniSeq` and `eulerMascheroniSeq'`).
-/


open Real Finset ArithmeticFunction

noncomputable section

namespace LeanClassics.DivisorProblem

/-- **Hyperbola identity**: with `M = ⌊√N⌋`,
`∑_{n ≤ N} ⌊N/n⌋ + M² = 2 ∑_{a ≤ M} ⌊N/a⌋`. -/
lemma hyperbola (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (N / n : ℕ) : ℤ) + (Nat.sqrt N : ℤ) * Nat.sqrt N =
      2 * ∑ a ∈ Ioc 0 (Nat.sqrt N), (N / a : ℕ) := by
  set M := Nat.sqrt N
  have hM : M ≤ N := Nat.sqrt_le_self N
  have hMM : M * M ≤ N := by have := Nat.sqrt_le' N; rwa [sq] at this
  have hlt : N < (M + 1) * (M + 1) := by have := Nat.lt_succ_sqrt' N; rwa [sq] at this
  -- `⌊N/a⌋` counts `b ∈ (0, N]` with `a b ≤ N`
  have hcount : ∀ a ∈ Ioc 0 N, ((N / a : ℕ) : ℤ) =
      ∑ b ∈ Ioc 0 N, if a * b ≤ N then (1 : ℤ) else 0 := fun a ha => by
    have ha0 : 0 < a := (mem_Ioc.mp ha).1
    rw [sum_boole]
    congr 1
    have : (Ioc 0 N).filter (fun b => a * b ≤ N) = Ioc 0 (N / a) := by
      ext b
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hb0, -⟩, hb⟩
        exact ⟨hb0, (Nat.le_div_iff_mul_le ha0).mpr (by linarith [mul_comm a b])⟩
      · rintro ⟨hb0, hb⟩
        have h1 := (Nat.le_div_iff_mul_le ha0).mp hb
        refine ⟨⟨hb0, ?_⟩, by linarith [mul_comm a b]⟩
        exact hb.trans (Nat.div_le_self N a)
    rw [this, Nat.card_Ioc, Nat.sub_zero]
  have hpt : ∀ a ∈ Ioc 0 N, ∀ b ∈ Ioc 0 N, (if a * b ≤ N then (1 : ℤ) else 0) =
      (if a ≤ M ∧ a * b ≤ N then 1 else 0) + (if b ≤ M ∧ a * b ≤ N then 1 else 0) -
        (if a ≤ M ∧ b ≤ M then 1 else 0) := fun a _ b _ => by
    by_cases ha : a ≤ M <;> by_cases hb : b ≤ M
    · have : a * b ≤ N := (Nat.mul_le_mul ha hb).trans hMM
      simp [ha, hb, this]
    · simp [ha, hb]
    · simp [ha, hb]
    · have : N < a * b := lt_of_lt_of_le hlt (Nat.mul_le_mul (by omega) (by omega))
      simp [ha, hb, Nat.not_le.mpr this]
  have hrow : ∀ a ∈ Ioc 0 M, ((N / a : ℕ) : ℤ) =
      ∑ b ∈ Ioc 0 N, if a ≤ M ∧ a * b ≤ N then (1 : ℤ) else 0 := fun a ha => by
    have ha' : a ∈ Ioc 0 N := by
      simp only [mem_Ioc] at ha ⊢; exact ⟨ha.1, ha.2.trans hM⟩
    rw [hcount a ha']
    refine sum_congr rfl fun b _ => ?_
    simp [(mem_Ioc.mp ha).2]
  have hsub : Ioc 0 M ⊆ Ioc 0 N := Ioc_subset_Ioc_right hM
  have hA : (∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, if a ≤ M ∧ a * b ≤ N then (1 : ℤ) else 0) =
      ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℤ) := by
    rw [← sum_subset hsub fun a ha hna => ?_]
    · exact (sum_congr rfl hrow).symm
    · refine sum_eq_zero fun b _ => ?_
      have : ¬ a ≤ M := fun h => hna (by simp only [mem_Ioc] at ha ⊢; exact ⟨ha.1, h⟩)
      simp [this]
  have hB : (∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, if b ≤ M ∧ a * b ≤ N then (1 : ℤ) else 0) =
      ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℤ) := by
    rw [sum_comm, ← hA]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  have hC : (∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, if a ≤ M ∧ b ≤ M then (1 : ℤ) else 0) =
      (M : ℤ) * M := by
    have : ∀ a ∈ Ioc 0 N, (∑ b ∈ Ioc 0 N, if a ≤ M ∧ b ≤ M then (1 : ℤ) else 0) =
        if a ≤ M then (M : ℤ) else 0 := fun a _ => by
      split_ifs with ha
      · simp only [ha, true_and]
        rw [sum_boole]
        have : (Ioc 0 N).filter (fun b => b ≤ M) = Ioc 0 M := by
          ext b; simp only [mem_filter, mem_Ioc]; omega
        rw [this, Nat.card_Ioc, Nat.sub_zero]
      · simp [ha]
    rw [sum_congr rfl this, ← sum_filter]
    have : (Ioc 0 N).filter (fun a => a ≤ M) = Ioc 0 M := by
      ext b; simp only [mem_filter, mem_Ioc]; omega
    rw [this, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  rw [sum_congr rfl hcount, sum_congr rfl fun a _ => sum_congr rfl (hpt a ‹_›)]
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [hA, hB, hC]
  push_cast
  ring

/-- `0 ≤ N H_M − ∑_{a ≤ M} ⌊N/a⌋ ≤ M`. -/
lemma floor_sum (N M : ℕ) :
    0 ≤ (N : ℝ) * (harmonic M : ℝ) - ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ) ∧
      (N : ℝ) * (harmonic M : ℝ) - ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ) ≤ M := by
  have hH : (N : ℝ) * (harmonic M : ℝ) = ∑ a ∈ Ioc 0 M, (N : ℝ) / a := by
    rw [harmonic_eq_sum_Icc, show Icc 1 M = Ioc 0 M by ext; simp; omega]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [div_eq_mul_inv]
  rw [hH, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun a _ => sub_nonneg.mpr (Nat.cast_div_le)
  · have : ∀ a ∈ Ioc 0 M, (N : ℝ) / a - ((N / a : ℕ) : ℝ) ≤ 1 := fun a ha => by
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
      have hdm := Nat.div_add_mod N a
      have hlt : N % a < a := Nat.mod_lt _ (mem_Ioc.mp ha).1
      have e : (N : ℝ) = a * ((N / a : ℕ) : ℝ) + ((N % a : ℕ) : ℝ) := by exact_mod_cast hdm.symm
      have hlt' : ((N % a : ℕ) : ℝ) < a := by exact_mod_cast hlt
      rw [div_sub' ha0.ne', div_le_one ha0, e]
      nlinarith
    refine (sum_le_sum this).trans ?_
    simp

/-- `0 ≤ H_M − Real.log M − γ ≤ 1/M` for `M ≥ 1`. -/
lemma harmonic_approx {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ (harmonic M : ℝ) - Real.log M - eulerMascheroniConstant ∧
      (harmonic M : ℝ) - Real.log M - eulerMascheroniConstant ≤ 1 / M := by
  have hM0 : M ≠ 0 := by omega
  have h1 := eulerMascheroniConstant_lt_eulerMascheroniSeq' M
  have h2 := eulerMascheroniSeq_lt_eulerMascheroniConstant M
  rw [eulerMascheroniSeq', if_neg hM0] at h1
  rw [eulerMascheroniSeq] at h2
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  have hl : Real.log ((M : ℝ) + 1) - Real.log M ≤ 1 / M := by
    rw [← Real.log_div (by positivity) hMr.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((M : ℝ) + 1) / M by positivity)
    have e : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
    linarith
  constructor <;> linarith

/-- **Dirichlet's divisor problem, with error `10 √N`**: for `N ≥ 1`,
`|∑_{n ≤ N} d(n) − N Real.log N − (2γ − 1) N| ≤ 10 √N`. -/
theorem abs_sum_sigma_zero_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, ((sigma 0 n : ℕ) : ℝ) -
        ((N : ℝ) * Real.log N + (2 * eulerMascheroniConstant - 1) * N)| ≤ 10 * √(N : ℝ) := by
  set M := Nat.sqrt N
  have hM1 : 1 ≤ M := Nat.sqrt_pos.mpr hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set s := √(N : ℝ)
  have hMs : (M : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsM : s < M + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hNs : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
  have hlogN : Real.log (N : ℝ) = 2 * Real.log s := by
    rw [Real.log_sqrt (Nat.cast_nonneg N)]; ring
  -- the hyperbola identity, over `ℝ`
  have hD : ∑ n ∈ Ioc 0 N, ((sigma 0 n : ℕ) : ℝ) =
      2 * ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ) - (M : ℝ) * M := by
    have h1 := sum_Ioc_sigma0_eq_sum_div N
    have h1' : (∑ n ∈ Ioc 0 N, ((sigma 0 n : ℕ) : ℝ)) = ∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h4 : (∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ)) + (M : ℝ) * M =
        2 * ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ) := by
      exact_mod_cast hyperbola N
    rw [h1']
    linarith
  obtain ⟨hE0, hE1⟩ := floor_sum N M
  obtain ⟨hH0, hH1⟩ := harmonic_approx hM1
  set E := (N : ℝ) * (harmonic M : ℝ) - ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ)
  set δ := (harmonic M : ℝ) - Real.log M - eulerMascheroniConstant
  have hMpos : (0 : ℝ) < M := by linarith
  -- `Real.log s − Real.log M ∈ [0, 1/M]`
  have hls0 : 0 ≤ Real.log s - Real.log M := by
    have := Real.log_le_log hMpos hMs; linarith
  have hls1 : Real.log s - Real.log M ≤ 1 / M := by
    rw [← Real.log_div (by linarith) hMpos.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s / M by positivity)
    have h' : s / M - 1 ≤ 1 / M := by
      rw [div_sub_one hMpos.ne', div_le_div_iff_of_pos_right hMpos]; linarith
    linarith
  -- `N/M ≤ 4M` and `N − M² ∈ [0, 2M]`
  have hNlt : (N : ℝ) < ((M : ℝ) + 1) ^ 2 := by
    rw [hNs]; exact pow_lt_pow_left₀ hsM (by positivity) (by norm_num)
  have hNM : (N : ℝ) / M ≤ 4 * M := by
    rw [div_le_iff₀ hMpos]; nlinarith
  have hNM2 : (M : ℝ) * M ≤ N := by
    rw [hNs]; nlinarith
  have hNM3 : (N : ℝ) - M * M ≤ 2 * M := by
    have : (N : ℝ) ≤ (M : ℝ) * M + 2 * M := by
      have hint : N ≤ M * M + 2 * M := by
        have := Nat.lt_succ_sqrt' N; rw [sq] at this; nlinarith
      exact_mod_cast hint
    linarith
  have key : ∑ n ∈ Ioc 0 N, ((sigma 0 n : ℕ) : ℝ) -
      ((N : ℝ) * Real.log N + (2 * eulerMascheroniConstant - 1) * N) =
      2 * N * δ - 2 * N * (Real.log s - Real.log M) + (N - M * M) - 2 * E := by
    rw [hD, hlogN]; simp only [E, δ]; ring
  have hNd : 2 * N * δ ≤ 8 * M := by
    have : (N : ℝ) * δ ≤ N * (1 / M) := mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg N)
    rw [mul_one_div] at this
    nlinarith
  have hNl : 2 * N * (Real.log s - Real.log M) ≤ 8 * M := by
    have : (N : ℝ) * (Real.log s - Real.log M) ≤ N * (1 / M) :=
      mul_le_mul_of_nonneg_left hls1 (Nat.cast_nonneg N)
    rw [mul_one_div] at this
    nlinarith
  have hNd0 : 0 ≤ 2 * N * δ := by positivity
  have hNl0 : 0 ≤ 2 * N * (Real.log s - Real.log M) := by positivity
  rw [key, abs_le]
  constructor <;> nlinarith

end LeanClassics.DivisorProblem

section DivisorSection

open Filter Asymptotics Real

namespace DirichletDivisorProblem

/-- The divisor summatory function `D(x) = ∑_{n ≤ x} d(n)`. -/
noncomputable def divisorSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)

/-- The error term `Δ(x) = D(x) - x log x - (2γ - 1) x`. -/
noncomputable def divisorError (x : ℝ) : ℝ :=
  divisorSummatory x - x * Real.log x - (2 * eulerMascheroniConstant - 1) * x

end DirichletDivisorProblem

end DivisorSection



/-!
# Dirichlet's `O(√x)` bound for the divisor problem, in formal-conjectures' exact wording

The statement below is copied verbatim from google-deepmind/formal-conjectures,
`FormalConjectures/Wikipedia/DirichletDivisorProblem.lean` (commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`;
Apache-2.0, Copyright 2026 The Formal Conjectures Authors), under the same `open` line and namespace;
`divisorError` is FC's definition (copied in `HardyOmegaFC/Divisor.lean`).
`controls/hardy_omega_fc_fidelity.py` checks the statement, namespace and `open` line token for token.

Proof: the integer case is `LeanClassics.DivisorProblem.abs_sum_sigma_zero_sub_le` (hyperbola method,
`|∑_{n≤N} d(n) − N log N − (2γ−1)N| ≤ 10√N`, already in rh-lab); passing from `N = ⌊x⌋` to real `x` costs
`0 ≤ x log x − N log N ≤ log x + 1` and `|2γ−1|`. No hypothesis.
-/


open Filter Asymptotics Real

namespace DirichletDivisorProblem

namespace DirichletD0

/-- FC's `divisorSummatory` at `x` is the integer sum at `⌊x⌋₊`. -/
lemma divisorSummatory_eq (x : ℝ) :
    divisorSummatory x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) := by
  unfold divisorSummatory
  have e : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.sigma_zero_apply]

/-- `0 ≤ x log x − N log N ≤ log x + 1` for `1 ≤ N ≤ x < N + 1`. -/
lemma xlogx_sub_le {x : ℝ} {N : ℕ} (hN : 1 ≤ N) (hNx : (N : ℝ) ≤ x) (hxN : x < N + 1) :
    |x * Real.log x - N * Real.log N| ≤ Real.log x + 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < x := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hle : Real.log N ≤ Real.log x := Real.log_le_log hN0 hNx
  -- `log x − log N = log (x/N) ≤ x/N − 1`
  have hdiff : Real.log x - Real.log N ≤ x / N - 1 := by
    rw [← Real.log_div hx0.ne' hN0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hN' : (N : ℝ) * (Real.log x - Real.log N) ≤ x - N := by
    have := mul_le_mul_of_nonneg_left hdiff hN0.le
    have e2 : (N : ℝ) * (x / N - 1) = x - N := by field_simp
    linarith
  have e : x * Real.log x - N * Real.log N = (x - N) * Real.log x + N * (Real.log x - Real.log N) := by ring
  have h0 : 0 ≤ x * Real.log x - N * Real.log N := by
    rw [e]; have := mul_nonneg (sub_nonneg.mpr hNx) hlogx
    have := mul_nonneg hN0.le (sub_nonneg.mpr hle); linarith
  rw [abs_of_nonneg h0, e]
  have h1 : (x - N) * Real.log x ≤ Real.log x := by
    have : x - N ≤ 1 := by linarith
    nlinarith
  linarith

/-- `log x ≤ 2 √x` for `x > 0`. -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  rw [show Real.log x = 2 * Real.log √x by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num]
  have := Real.log_le_sub_one_of_pos hs
  linarith

/-- **Explicit form.** For `x ≥ 1`, `|Δ(x)| ≤ (13 + |2γ − 1|) √x`. -/
theorem abs_divisorError_le {x : ℝ} (hx : 1 ≤ x) :
    |divisorError x| ≤ (13 + |2 * eulerMascheroniConstant - 1|) * √x := by
  set N : ℕ := ⌊x⌋₊ with hNdef
  set c : ℝ := 2 * eulerMascheroniConstant - 1 with hc
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hx0 : 0 < x := by linarith
  have hsx : 1 ≤ √x := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hx
  have hsN : √(N : ℝ) ≤ √x := Real.sqrt_le_sqrt hNx
  have hI := LeanClassics.DivisorProblem.abs_sum_sigma_zero_sub_le hN
  have hL := xlogx_sub_le hN hNx hxN
  have hlog := log_le_two_sqrt hx0
  have hxNc : |c * N - c * x| ≤ |c| := by
    rw [← mul_sub, abs_mul]
    have : |(N : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg c]
  have e : divisorError x =
      (∑ n ∈ Finset.Ioc 0 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) - ((N : ℝ) * Real.log N + c * N))
        - (x * Real.log x - N * Real.log N) + (c * N - c * x) := by
    unfold divisorError; rw [divisorSummatory_eq]; ring
  rw [e]
  calc _ ≤ |∑ n ∈ Finset.Ioc 0 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) - ((N : ℝ) * Real.log N + c * N)|
          + |x * Real.log x - N * Real.log N| + |c * N - c * x| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ 10 * √(N : ℝ) + (Real.log x + 1) + |c| := by gcongr
    _ ≤ (13 + |c|) * √x := by nlinarith [abs_nonneg c]

end DirichletD0

/-- Dirichlet's bound [Di49]: $\Delta(x) = O(x^{1/2})$. -/
theorem divisor_error_dirichlet :
    divisorError =O[atTop] fun x => Real.sqrt x := by
  refine IsBigO.of_bound (13 + |2 * eulerMascheroniConstant - 1|) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  exact DirichletD0.abs_divisorError_le hx

end DirichletDivisorProblem


open Finset ArithmeticFunction
open scoped ArithmeticFunction zeta

namespace PiltzCube

def cubeSum (N : ℕ) (f : ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, f a b c

private theorem rotate (N : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    cubeSum N (fun a b c ↦ f b c a) = cubeSum N f := by
  unfold cubeSum
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_comm

private theorem restrict_sum (f : ℕ → ℤ) {m N : ℕ} (hm : m ≤ N) :
    ∑ a ∈ Icc 1 N, (if a ≤ m then f a else 0) = ∑ a ∈ Icc 1 m, f a := by
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_Icc]
  omega

private theorem count_last {d N : ℕ} (hd : 0 < d) :
    ∑ c ∈ Icc 1 N, (if d*c ≤ N then (1:ℤ) else 0) = (N/d : ℕ) := by
  simp_rw [mul_comm d, ← Nat.le_div_iff_mul_le hd]
  rw [restrict_sum _ (Nat.div_le_self N d)]
  simp [Nat.card_Icc]

def twoCount (N : ℕ) : ℤ := ∑ b ∈ Icc 1 N, (N/b : ℕ)

private theorem count_last_two {a N : ℕ} (ha : 0 < a) :
    ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, (if a*b*c ≤ N then (1:ℤ) else 0) = twoCount (N/a) := by
  have hfloor : ∑ b ∈ Icc 1 N, (↑(N/(a*b)) : ℤ) =
      ∑ b ∈ Icc 1 N, (if b ≤ N/a then (↑((N/a)/b) : ℤ) else 0) := by
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← Nat.div_div_eq_div_mul]
    by_cases hb : b ≤ N/a
    · simp [hb]
    · simp [hb, Nat.div_eq_of_lt (lt_of_not_ge hb)]
  calc
    _ = ∑ b ∈ Icc 1 N, (↑(N/(a*b)) : ℤ) := by
      refine sum_congr rfl fun b hb ↦ count_last (Nat.mul_pos ha ?_)
      have h := (mem_Icc.mp hb).1
      omega
    _ = _ := by rw [hfloor, restrict_sum _ (Nat.div_le_self N a), twoCount]

private theorem d3_cube (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (d.divisors.card : ℤ)) =
      cubeSum N (fun a b c ↦ if a*b*c ≤ N then 1 else 0) := by
  have he (n : ℕ) : (∑ d ∈ n.divisors, (d.divisors.card : ℤ)) = ((ζ : ArithmeticFunction ℤ)^3) n := by
    rw [show (3 : ℕ) = 2+1 by decide, pow_succ, coe_mul_zeta_apply]
    refine sum_congr rfl fun d _ => ?_
    rw [pow_two,coe_mul_zeta_apply]
    calc
      _ = ∑ _ ∈ d.divisors, (1 : ℤ) := by simp
      _ = _ := sum_congr rfl fun m hm ↦ by simp [zeta_apply_ne (Nat.pos_of_mem_divisors hm).ne']
  have hI (N : ℕ) : Icc 1 N = Ioc 0 N := by ext n; simp; omega
  rw [cubeSum]
  simp_rw [he, hI]
  rw [show (3 : ℕ) = 1+1+1 by decide, pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [ArithmeticFunction.natCoe_apply, zeta_apply_ne (mem_Ioc.mp ha).1.ne', Nat.cast_one, one_mul,
    show (ζ : ArithmeticFunction ℤ)^(1+1) = ζ * ζ by rw [pow_succ',pow_one],
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  simp_rw [← hI]
  rw [count_last_two (mem_Ioc.mp ha).1, twoCount]
  refine sum_congr rfl fun b hb ↦ ?_
  have hb' := (mem_Icc.mp hb).1
  simp only [ArithmeticFunction.natCoe_apply, zeta_apply_ne (show b ≠ 0 by omega), Nat.cast_one,
    one_mul]
  calc
    _ = ∑ _n ∈ Icc 1 (N/a/b), (1 : ℤ) := by
      refine sum_congr rfl fun n hn ↦ ?_
      simp [zeta_apply_ne (show n ≠ 0 by have := (mem_Icc.mp hn).1; omega)]
    _ = _ := by simp [Nat.card_Icc]

/-- Three-dimensional hyperbola identity with any integer cutoff between the two adjacent cubes. -/
theorem hyperbola_three (N m : ℕ) (hl : m^3 ≤ N) (hr : N < (m+1)^3) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (d.divisors.card : ℤ)) =
      3 * (∑ a ∈ Icc 1 m, twoCount (N/a)) -
      3 * (∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, (↑(N/(a*b)) : ℤ)) + (m : ℤ)^3 := by
  have hm : m ≤ N := by
    cases m with
    | zero => omega
    | succ m => nlinarith [show m^3 ≥ 0 by positivity, show m^2 ≥ 0 by positivity]
  let W (a b c : ℕ) : ℤ := if a*b*c ≤ N then 1 else 0
  let S (a b c : ℕ) : ℤ := if a ≤ m then W a b c else 0
  let T (a b c : ℕ) : ℤ := if a ≤ m ∧ b ≤ m then W a b c else 0
  let U (a b c : ℕ) : ℤ := if a ≤ m ∧ b ≤ m ∧ c ≤ m then 1 else 0
  have hf (a b c : ℕ) : W a b c = S a b c + S b c a + S c a b -
      (T a b c + T b c a + T c a b) + U a b c := by
    have he1 : b*c*a = a*b*c := by ring
    have he2 : c*a*b = a*b*c := by ring
    have hlarge (ha : ¬ a ≤ m) (hb : ¬ b ≤ m) (hc : ¬ c ≤ m) : ¬ a*b*c ≤ N := by
      have h : (m+1)^3 ≤ a*b*c := by rw [pow_succ,pow_two]; gcongr <;> omega
      omega
    have hsmall (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) : a*b*c ≤ N := by
      refine le_trans ?_ hl
      rw [pow_succ,pow_two]
      gcongr
    simp only [S,T,U,W,he1,he2]
    by_cases ha : a ≤ m <;> by_cases hb : b ≤ m <;> by_cases hc : c ≤ m <;>
      simp [ha,hb,hc,hlarge,hsmall] <;> split <;> simp_all
  have hh : cubeSum N W = 3*cubeSum N S - 3*cubeSum N T + cubeSum N U := by
    unfold cubeSum at ⊢
    simp_rw [hf]
    simp only [sum_add_distrib, sum_sub_distrib]
    change cubeSum N S + cubeSum N (fun a b c ↦ S b c a) + cubeSum N (fun a b c ↦ S c a b) -
      (cubeSum N T + cubeSum N (fun a b c ↦ T b c a) + cubeSum N (fun a b c ↦ T c a b)) +
      cubeSum N U = _
    have hS2 := (rotate N (fun a b c ↦ S b c a)).trans (rotate N S)
    have hT2 := (rotate N (fun a b c ↦ T b c a)).trans (rotate N T)
    rw [rotate N S, hS2, rotate N T, hT2]
    unfold cubeSum
    ring
  have hS : cubeSum N S = ∑ a ∈ Icc 1 m, twoCount (N/a) := by
    unfold cubeSum S
    simp_rw [sum_ite_irrel, sum_const_zero, restrict_sum _ hm]
    exact sum_congr rfl fun a ha ↦ count_last_two (by have := (mem_Icc.mp ha).1; omega)
  have hT : cubeSum N T = ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, (↑(N/(a*b)) : ℤ) := by
    unfold cubeSum T
    simp_rw [ite_and, sum_ite_irrel, sum_const_zero, restrict_sum _ hm]
    refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ count_last (Nat.mul_pos ?_ ?_)
    · have := (mem_Icc.mp ha).1; omega
    · have := (mem_Icc.mp hb).1; omega
  have hU : cubeSum N U = (m : ℤ)^3 := by
    unfold cubeSum U
    simp_rw [ite_and, sum_ite_irrel, sum_const_zero, restrict_sum _ hm]
    simp [Nat.card_Icc, pow_succ, mul_comm]
  rw [d3_cube]
  change cubeSum N W = _
  rw [hh,hS,hT,hU]

end PiltzCube

set_option pp.fullNames true in
#print axioms PiltzCube.hyperbola_three


open Finset Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PiltzLogMoment

noncomputable def f (t : ℝ) := Real.log t / t

private theorem continuous_f : ContinuousOn f (Set.Ici 3) := by
  have hc : ContinuousOn Real.log (Set.Ici 3) := by
    apply Real.continuousOn_log.mono
    intro x hx h0
    have hx' : 3 ≤ x := hx
    have hx0 : x = 0 := h0
    linarith
  apply hc.div continuousOn_id
  · intro x hx
    have : 3 ≤ x := hx
    change x ≠ 0
    linarith

private theorem anti_f : AntitoneOn f (Set.Ici 3) := by
  have hd (t : ℝ) (ht : t ∈ interior (Set.Ici 3)) :
      HasDerivAt f ((1 - Real.log t) / (t^2)) t := by
    rw [interior_Ici] at ht
    have ht' : 3 < t := ht
    have ht0 : 0 < t := by linarith
    have h := (Real.hasDerivAt_log ht0.ne').div (hasDerivAt_id t) ht0.ne'
    change HasDerivAt (Real.log / id) _ t
    simpa [inv_mul_cancel₀ ht0.ne'] using h
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) continuous_f
  · exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t ht).deriv]
    rw [interior_Ici] at ht
    have ht' : 3 < t := ht
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<3) ht'.le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_three_gt_d9]) (sq_nonneg t)

private theorem integral_f {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, f t) = (Real.log b)^2 / 2 - (Real.log a)^2 / 2 := by
  let F (t : ℝ) := (Real.log t)^2 / 2
  have hp : Set.uIcc a b ⊆ Set.Ici 3 := by
    rw [Set.uIcc_of_le hab]
    exact fun _ ht ↦ ha.trans ht.1
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt F (f t) t := by
    have ht' : 3 ≤ t := hp ht
    have h := ((Real.hasDerivAt_log (by linarith : t ≠ 0)).pow 2).div_const 2
    convert h using 1
    unfold f
    ring
  exact integral_eq_sub_of_hasDerivAt hd ((continuous_f.mono hp).intervalIntegrable)

noncomputable def moment (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, f k

private noncomputable def error (n : ℕ) := moment n - (Real.log n)^2 / 2

private theorem one_step {n : ℕ} (hn : 3 ≤ n) :
    error (n+1) ≤ error n ∧ error n - f n ≤ error (n+1) - f (n+1 : ℕ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : AntitoneOn f (Set.Icc (n : ℝ) ((n : ℝ)+↑(1:ℕ))) :=
    anti_f.mono fun _ hx ↦ hnR.trans hx.1
  have hUpper := AntitoneOn.integral_le_sum (x₀ := (n : ℝ)) (a := 1) hi
  have hLower := AntitoneOn.sum_le_integral (x₀ := (n : ℝ)) (a := 1) hi
  simp only [sum_range_one, Nat.cast_zero, Nat.cast_one, zero_add, add_zero] at hUpper hLower
  rw [integral_f hnR (by linarith)] at hUpper hLower
  have hrec : moment (n+1) = moment n + f (n+1 : ℕ) := by
    unfold moment
    rw [sum_Icc_succ_top (show 1 ≤ n+1 by omega)]
  simp only [error, hrec, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

/-- The first truncated logarithmic harmonic moment has an error at most log(n)/n. -/
theorem moment_error : ∃ g : ℝ, ∀ n : ℕ, 3 ≤ n →
    |moment n - (Real.log n)^2/2 - g| ≤ Real.log n/n := by
  let E (n : ℕ) := error (n+3)
  let L (n : ℕ) := error (n+3) - f (n+3 : ℕ)
  have hav : Antitone E := antitone_nat_of_succ_le fun n ↦ by
    simpa [E, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (one_step (n := n+3) (by omega)).1
  have hmv : Monotone L := monotone_nat_of_le_succ fun n ↦ by
    change error (n+3) - f (n+3 : ℕ) ≤ error ((n+1)+3) - f ((n+1)+3 : ℕ)
    rw [show (n+1)+3 = (n+3)+1 by omega]
    exact (one_step (n := n+3) (by omega)).2
  have hf0 (n : ℕ) : 0 ≤ f (n+3 : ℕ) := by
    unfold f
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n+3 by omega))) (Nat.cast_nonneg _)
  have hb : BddBelow (Set.range E) := by
    refine ⟨L 0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hmv (Nat.zero_le n)).trans (sub_le_self _ (hf0 n))
  let g := ⨅ n, E n
  have hE : Tendsto E atTop (𝓝 g) := tendsto_atTop_ciInf hav hb
  have hp : Tendsto f atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0)
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht : Tendsto (fun n : ℕ ↦ ((n+3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hL : Tendsto L atTop (𝓝 g) := by simpa [L, E] using hE.sub (hp.comp ht)
  refine ⟨g,fun n hn ↦ ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n-3,by omega⟩
  have hl := hav.le_of_tendsto hE k
  have hu := hmv.ge_of_tendsto hL k
  change |E k-g| ≤ f (k+3 : ℕ)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  change E k - f (k+3 : ℕ) ≤ g at hu
  linarith

private noncomputable def corrected (n : ℕ) := error n - f n / 2

private theorem second_deriv {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 f x = (2 * Real.log x - 3) / x^3 := by
  have h1 {y : ℝ} (hy : 0 < y) : deriv f y = (1-Real.log y)/y^2 := by
    change deriv (Real.log / id) y = _
    have h := (Real.hasDerivAt_log hy.ne').div (hasDerivAt_id y) hy.ne'
    simpa [inv_mul_cancel₀ hy.ne'] using h.deriv
  have he : deriv f =ᶠ[𝓝 x] fun y ↦ (1-Real.log y)/y^2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact h1 hy
  have hd := ((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_log hx.ne')).div
    ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hx.ne')
  rw [show iteratedDeriv 2 f x = deriv (deriv f) x by
    rw [show 2 = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one], he.deriv_eq]
  change deriv (((fun _ : ℝ ↦ 1) - Real.log) / id^2) x = _
  rw [hd.deriv]
  change ((0-x⁻¹)*x^2-(1-Real.log x)*((2:ℕ)*x^1*1))/(x^2)^2 = _
  field_simp [hx.ne']
  ring

private theorem corrected_step {n : ℕ} (hn : 3 ≤ n) :
    |corrected (n+1) - corrected n| ≤ (1/2)*((1/(n : ℝ)) - 1/((n : ℝ)+1)) := by
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let a : ℝ := n
  let b := a+1
  have hab : a < b := by dsimp [b]; linarith
  have hC (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ 2 f t := by
    change ContDiffAt ℝ 2 (fun z : ℝ ↦ Real.log z/z) t
    exact (Real.contDiffAt_log.mpr ht.ne').div contDiffAt_id ht.ne'
  have hC' : ContDiffOn ℝ 2 f (Set.uIcc a b) := by
    rw [Set.uIcc_of_lt hab]
    exact fun t ht ↦ (hC t (hn0.trans_le ht.1)).contDiffWithinAt
  have hpp (t : ℝ) : |iteratedDerivWithin 2 f (Set.uIcc a b) t| ≤ 3/(n : ℝ)^2 := by
    rw [Set.uIcc_of_lt hab]
    by_cases ht : t ∈ Set.Icc a b
    · have ht0 : 0 < t := hn0.trans_le ht.1
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (hC t ht0) ht, second_deriv ht0]
      have htn : 3 ≤ t := hnR.trans ht.1
      have hlog0 := Real.log_nonneg (show 1 ≤ t by linarith)
      have hlog := Real.log_le_sub_one_of_pos ht0
      have hh : |2 * Real.log t-3| ≤ 3*t := by rw [abs_le]; constructor <;> linarith
      rw [abs_div, abs_of_pos (pow_pos ht0 3)]
      calc
        _ ≤ (3*t)/t^3 := div_le_div_of_nonneg_right hh (by positivity)
        _ = 3/t^2 := by field_simp
        _ ≤ _ := by gcongr; exact ht.1
    · change |iteratedDerivWithin (1+1) f (Set.Icc a b) t| ≤ _
      rw [iteratedDerivWithin_succ,
        derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]), abs_zero]
      positivity
  have h := trapezoidal_error_le_of_c2 hC' hpp (N := 1) (by decide)
  rw [trapezoidal_error, trapezoidal_integral_one, integral_f hnR hab.le] at h
  have hrec : moment (n+1) = moment n + f (n+1 : ℕ) := by
    unfold moment
    rw [sum_Icc_succ_top (show 1 ≤ n+1 by omega)]
  have he : corrected (n+1)-corrected n = (b-a)/2*(f a+f b) -
      ((Real.log b)^2/2-(Real.log a)^2/2) := by
    simp only [corrected,error,hrec,Nat.cast_add,Nat.cast_one,a,b]
    ring
  rw [he]
  have hh : |b-a| = 1 := by simp [b]
  rw [hh] at h
  norm_num only [one_pow, one_mul, Nat.cast_one, mul_one] at h
  have hn1 : 0 < (n : ℝ)+1 := by linarith
  have hh' : (3/(n : ℝ)^2)/12 ≤ (1/2)*(1/(n : ℝ)-1/((n : ℝ)+1)) := by
    field_simp [hn0.ne',hn1.ne']
    linarith
  exact h.trans hh'

/-- Endpoint correction removes the logarithm from the error in the first moment. -/
theorem corrected_moment_error : ∃ g : ℝ, ∀ n : ℕ, 3 ≤ n →
    |moment n - (Real.log n)^2/2 - (Real.log n)/(2*(n : ℝ)) - g| ≤ 1/(2*(n : ℝ)) := by
  obtain ⟨g,hg⟩ := moment_error
  have hf : Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0)
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hE : Tendsto error atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hf
    filter_upwards [eventually_ge_atTop 3] with n hn
    simpa [Real.norm_eq_abs,error,f] using hg n hn
  have hC : Tendsto corrected atTop (𝓝 g) := by
    change Tendsto (fun n : ℕ ↦ error n - f n/2) atTop (𝓝 g)
    simpa using hE.sub (hf.div_const 2)
  refine ⟨g,fun n hn ↦ ?_⟩
  have hh (k : ℕ) : |corrected (n+k)-corrected n| ≤
      (1/2)*(1/(n : ℝ)-1/((n+k : ℕ) : ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := corrected_step (n := n+k) (by omega)
      rw [show n+(k+1) = n+k+1 by omega]
      have he : corrected (n+k+1) - corrected n =
          (corrected (n+k+1)-corrected (n+k)) + (corrected (n+k)-corrected n) := by ring
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add h ih).trans ?_)
      push_cast
      ring_nf
      linarith
  have hb (k : ℕ) : |corrected (n+k)-corrected n| ≤ 1/(2*(n : ℝ)) := by
    refine (hh k).trans ?_
    have hpos : 0 ≤ 1 / ((n+k : ℕ) : ℝ) := by positivity
    rw [show 1/(2*(n : ℝ)) = (1/2)*(1/(n : ℝ)) by ring]
    linarith
  have ht := tendsto_add_atTop_nat n
  have ht' : Tendsto (fun k : ℕ ↦ corrected (n+k)) atTop (𝓝 g) := by
    simpa [Function.comp_def, Nat.add_comm] using hC.comp ht
  have hl := le_of_tendsto ((ht'.sub tendsto_const_nhds).abs) (Eventually.of_forall hb)
  rw [abs_sub_comm] at hl
  have he : moment n - (Real.log n)^2/2 - (Real.log n)/(2*n) = corrected n := by
    unfold corrected error f
    ring
  rwa [he]

end PiltzLogMoment

set_option pp.fullNames true in
#print axioms PiltzLogMoment.moment_error
set_option pp.fullNames true in
#print axioms PiltzLogMoment.corrected_moment_error


open Filter Finset
open scoped Topology

namespace PiltzHarmonicCorrected

noncomputable def Hc (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - 1/(2 * (n : ℝ))

private theorem log_ratio_bounds {t : ℝ} (ht : 1 ≤ t) :
    2/(2*t+1) ≤ Real.log ((t+1)/t) ∧
      Real.log ((t+1)/t) ≤ 1/(2*t)+1/(2*(t+1)) := by
  let z := 1/(2*t+1)
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t+1 := by linarith
  have hden : 0 < 2*t+1 := by linarith
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z < 1 := (div_lt_one hden).mpr (by linarith)
  have hzn : 1-z ≠ 0 := by linarith
  have hratio : (1+z)/(1-z) = (t+1)/t := by
    field_simp [hzn, ht0.ne']
    dsimp [z]
    field_simp
    ring
  have hlo := Real.sum_range_le_log_div hz0 hz1 1
  have hhi := Real.log_div_le_sum_range_add hz0 hz1 1
  norm_num [sum_range_succ] at hlo hhi
  rw [hratio] at hlo hhi
  have he0 : 2*z = 2/(2*t+1) := by dsimp [z]; ring
  have he1 : 2 * (z + z^3 /(1-z^2)) = 1/(2*t)+1/(2*(t+1)) := by
    have hz2 : 1-z^2 ≠ 0 := by nlinarith
    field_simp
    dsimp [z]
    field_simp
    ring
  constructor <;> linarith

private theorem Hc_step {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Hc (n+1) - Hc n ∧
      Hc (n+1) - Hc n ≤ 1/(n : ℝ)^2 - 1/((n : ℝ)+1)^2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ)+1 := by linarith
  have hnn : 0 < 2*(n : ℝ)+1 := by linarith
  have he : Hc (n+1) - Hc n =
      1/(2*(n : ℝ))+1/(2*((n : ℝ)+1)) - Real.log (((n : ℝ)+1)/n) := by
    unfold Hc
    rw [harmonic_succ, Real.log_div hn1.ne' hn0.ne']
    push_cast
    field_simp
    ring
  rw [he]
  obtain ⟨hl,hu⟩ := log_ratio_bounds hnR
  refine ⟨by linarith, ?_⟩
  suffices h :
      1/(2*(n : ℝ)) + 1/(2*((n : ℝ)+1)) - 2/(2*(n : ℝ)+1) ≤
        1/(n : ℝ)^2 - 1/((n : ℝ)+1)^2 by linarith
  field_simp
  nlinarith [sq_nonneg (n : ℝ)]

private theorem Hc_asymptotic : Tendsto Hc atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hH : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    apply Real.tendsto_eulerMascheroniSeq'.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    simp [Real.eulerMascheroniSeq', hn]
  have hz : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := hH.sub (hz.const_mul (1/2 : ℝ))
  have he (n : ℕ) : (harmonic n : ℝ) - Real.log n - (1/2 : ℝ) * (n : ℝ)⁻¹ = Hc n := by
    unfold Hc
    simp only [one_div, mul_inv_rev]
    ring
  exact (by simpa only [mul_zero, sub_zero] using ht :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n - (1/2 : ℝ) * (n : ℝ)⁻¹)
      atTop (𝓝 Real.eulerMascheroniConstant)).congr he

theorem Hc_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.eulerMascheroniConstant - Hc n ∧
      Real.eulerMascheroniConstant - Hc n ≤ 1/(n : ℝ)^2 := by
  have hadd : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hmono : Monotone (fun n : ℕ => Hc (n+1)) :=
    monotone_nat_of_le_succ fun n => sub_nonneg.mp (Hc_step (by omega : 1 ≤ n+1)).1
  have hanti : Antitone (fun n : ℕ => Hc (n+1) + 1/(((n+1 : ℕ) : ℝ)^2)) := by
    apply antitone_nat_of_succ_le
    intro n
    have h := (Hc_step (by omega : 1 ≤ n+1)).2
    push_cast at h ⊢
    linarith
  have hz : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => 1/((n : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, zero_pow (by decide : 2 ≠ 0)] using hz.pow 2
  have hlow := hmono.ge_of_tendsto (Hc_asymptotic.comp hadd) (n-1)
  have ht : Tendsto (fun i : ℕ => Hc (i+1) + 1/(((i+1 : ℕ) : ℝ)^2))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [add_zero, Function.comp_def] using (Hc_asymptotic.add hp).comp hadd
  have hhigh := hanti.le_of_tendsto ht (n-1)
  have he : n-1+1=n := by omega
  rw [he] at hlow hhigh
  constructor <;> linarith


end PiltzHarmonicCorrected



open Finset
open DirichletDivisorProblem

namespace PiltzFiniteError

noncomputable abbrev gamma := Real.eulerMascheroniConstant
noncomputable abbrev K := 13 + |2 * gamma - 1|

noncomputable def count (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 (Nat.floor x), ∑ d ∈ n.divisors, (d.divisors.card : ℝ)

private theorem binary_as_floor (y : ℝ) : divisorSummatory y = (PiltzCube.twoCount (Nat.floor y) : ℝ) := by
  rw [DirichletD0.divisorSummatory_eq, PiltzCube.twoCount, Int.cast_sum]
  have h := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div (Nat.floor y)
  norm_cast

theorem real_cube_identity {x : ℝ} {m : ℕ} (hx : 0 ≤ x)
    (hl : (m : ℝ)^3 ≤ x) (hr : x < ((m : ℝ)+1)^3) :
    count x = 3 * (∑ a ∈ Icc 1 m, divisorSummatory (x/(a : ℝ))) -
      3 * (∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, (Nat.floor (x/((a*b : ℕ) : ℝ)) : ℝ)) + (m : ℝ)^3 := by
  let N := Nat.floor x
  have hl' : m^3 ≤ N := Nat.le_floor (by exact_mod_cast hl)
  have hr' : N < (m+1)^3 := by exact_mod_cast (Nat.floor_le hx |>.trans_lt hr)
  have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (PiltzCube.hyperbola_three N m hl' hr')
  push_cast at h
  simp_rw [binary_as_floor, Nat.floor_div_natCast]
  exact h

private theorem sqrt_weight {m : ℕ} : ∑ a ∈ Icc 1 m, (Real.sqrt a)⁻¹ ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
    have hp : 0 < Real.sqrt (((m+1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hstep : (Real.sqrt (((m+1 : ℕ) : ℝ)))⁻¹ ≤
        2 * (Real.sqrt (((m+1 : ℕ) : ℝ)) - Real.sqrt (m : ℝ)) := by
      rw [← one_div, div_le_iff₀ hp]
      have h₁ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m+1))
      have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
      have hc : ((m+1:ℕ):ℝ) = m+1 := by push_cast; rfl
      rw [hc] at h₁
      rw [hc]
      nlinarith [sq_nonneg (Real.sqrt (((m+1 : ℕ) : ℝ)) - Real.sqrt (m : ℝ))]
    linarith

private lemma H (m : ℕ) : (harmonic m : ℝ) = ∑ d ∈ Icc 1 m, ((d : ℝ)⁻¹) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

private theorem single_sum_error {x : ℝ} {m : ℕ} (hx : 1 ≤ x) (hmx : (m : ℝ) ≤ x) :
    |(∑ a ∈ Icc 1 m, divisorSummatory (x/(a : ℝ))) -
      x * ((Real.log x + 2 * gamma - 1) * (harmonic m : ℝ) - PiltzLogMoment.moment m)| ≤
      2*K*Real.sqrt (x*m) := by
  have hx0 : 0 < x := by linarith
  let q (a : ℕ) : ℝ := x/(a : ℝ)
  have hsum : (∑ a ∈ Icc 1 m, (q a * Real.log (q a) + (2*gamma-1)*q a)) =
      x * ((Real.log x + 2*gamma - 1)*(harmonic m : ℝ)-PiltzLogMoment.moment m) := by
    rw [H, PiltzLogMoment.moment, mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a ha ↦ ?_
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := (mem_Icc.mp ha).1; omega)
    rw [show Real.log (q a) = Real.log x - Real.log a from Real.log_div hx0.ne' ha0.ne']
    dsimp [q, PiltzLogMoment.f]
    ring
  rw [← hsum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ Icc 1 m, |divisorSummatory (q a) - (q a * Real.log (q a) + (2*gamma-1)*q a)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 m, K * Real.sqrt (q a) := by
      apply sum_le_sum
      intro a ha
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := (mem_Icc.mp ha).1; omega)
      have hq : 1 ≤ q a := (le_div_iff₀ ha0).mpr (by
        simpa using (show (a : ℝ) ≤ m by exact_mod_cast (mem_Icc.mp ha).2).trans hmx)
      simpa only [divisorError, sub_add_eq_sub_sub] using DirichletD0.abs_divisorError_le hq
    _ = K * Real.sqrt x * (∑ a ∈ Icc 1 m, (Real.sqrt a)⁻¹) := by
      simp_rw [q, Real.sqrt_div hx0.le, div_eq_mul_inv, ← mul_assoc, mul_sum]
    _ ≤ _ := by
      rw [Real.sqrt_mul hx0.le]
      calc
        _ ≤ K * Real.sqrt x * (2*Real.sqrt m) := mul_le_mul_of_nonneg_left sqrt_weight (by positivity)
        _ = _ := by ring

set_option maxHeartbeats 600000 in
private theorem double_sum_error {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    |(∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, (Nat.floor (x / ((a*b : ℕ) : ℝ)) : ℝ)) -
      x * (harmonic m : ℝ)^2| ≤ (m : ℝ)^2 := by
  have he : x * (harmonic m : ℝ)^2 = ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, x/((a*b : ℕ) : ℝ) := by
    rw [pow_two, H, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun b hb ↦ ?_
    push_cast
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [he, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ Icc 1 m, |∑ b ∈ Icc 1 m, ((Nat.floor (x / ((a*b : ℕ) : ℝ)) : ℝ) - x/((a*b : ℕ) : ℝ))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, |(Nat.floor (x / ((a*b : ℕ) : ℝ)) : ℝ) - x/((a*b : ℕ) : ℝ)| :=
      sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, (1 : ℝ) := by
      refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
      have h0 : 0 ≤ x/((a*b : ℕ) : ℝ) := by positivity
      have h₁ := Nat.floor_le h0
      have h₂ := Nat.lt_floor_add_one (x/((a*b : ℕ) : ℝ))
      rw [abs_le]
      constructor <;> linarith
    _ = _ := by simp [Nat.card_Icc, pow_two]

theorem finite_error {x : ℝ} {m : ℕ} (hx : 1 ≤ x) (hmx : (m : ℝ) ≤ x)
    (hl : (m : ℝ)^3 ≤ x) (hr : x < ((m : ℝ)+1)^3) :
    |count x - (3*x*((Real.log x+2*gamma-1)*(harmonic m : ℝ) -
      PiltzLogMoment.moment m - (harmonic m : ℝ)^2) + (m : ℝ)^3)| ≤
      6*K*Real.sqrt (x*m) + 3*(m : ℝ)^2 := by
  have hA := single_sum_error hx hmx
  have hB := double_sum_error (by linarith : 0 ≤ x) m
  have h := real_cube_identity (by linarith : 0 ≤ x) hl hr
  rw [abs_le] at hA hB ⊢
  constructor <;> linarith [hA.1,hA.2,hB.1,hB.2]

end PiltzFiniteError

set_option pp.fullNames true in
#print axioms PiltzFiniteError.finite_error


open Finset PiltzFiniteError

namespace PiltzSharpEndpoint

private theorem gamma_bounds : 0 ≤ gamma ∧ gamma ≤ 1 := by
  constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,
    Real.eulerMascheroniConstant_lt_two_thirds]

private theorem harmonic_error {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (harmonic m : ℝ)-Real.log m-gamma ∧ (harmonic m : ℝ)-Real.log m-gamma ≤ 1/m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  simp only [Real.eulerMascheroniSeq', show m ≠ 0 by omega, ite_false] at hu
  unfold Real.eulerMascheroniSeq at hl
  have hlog := Real.log_le_sub_one_of_pos (x := ((m : ℝ)+1)/m) (by positivity)
  rw [Real.log_div (by positivity) hm0.ne', add_div, div_self hm0.ne', add_sub_cancel_left] at hlog
  exact ⟨by linarith,by linarith⟩

noncomputable def main (g x : ℝ) :=
  x * ((1/2)*(Real.log x)^2 + (3*gamma-1)*Real.log x + (1+3*gamma^2-3*gamma-3*g))

set_option maxHeartbeats 1000000 in
private theorem large_error {g x : ℝ} (hx : 27 ≤ x)
    (hg : ∀ n : ℕ, 3 ≤ n →
      |PiltzLogMoment.moment n - (Real.log n)^2/2 - (Real.log n)/(2*(n : ℝ)) - g| ≤ 1/(2*(n : ℝ))) :
    |count x-main g x| ≤ (6*K+34)*x^((2:ℝ)/3) := by
  have hx0 : 0 < x := by linarith
  let y := x^((1:ℝ)/3)
  let m := Nat.floor y
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hy3 : y^3 = x := by
    unfold y
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hy2 : y^2 = x^((2:ℝ)/3) := by
    unfold y
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    norm_num
  have hy : 3 ≤ y := by nlinarith [hy3]
  have hm : 3 ≤ m := Nat.le_floor (by simpa using hy)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hmy : (m : ℝ) ≤ y := Nat.floor_le hy0.le
  have hym : y < (m : ℝ)+1 := Nat.lt_floor_add_one y
  have hl : (m : ℝ)^3 ≤ x := hy3 ▸ pow_le_pow_left₀ hm0.le hmy 3
  have hr : x < ((m : ℝ)+1)^3 := hy3 ▸ pow_lt_pow_left₀ hym hy0.le (by decide)
  have hmx : (m : ℝ) ≤ x := by nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr hm1)]
  have hm2 : (m : ℝ)^2 ≤ y^2 := pow_le_pow_left₀ hm0.le hmy 2
  have hxkg : x-(m : ℝ)^3 ≤ 7*y^2 := by
    have h1 : 1 ≤ (m : ℝ)^2 := by nlinarith
    have h2 : (m : ℝ) ≤ (m : ℝ)^2 := by nlinarith
    linarith [show ((m : ℝ)+1)^3 = (m : ℝ)^3+3*(m : ℝ)^2+3*(m : ℝ)+1 by ring]
  have hsqrt : Real.sqrt (x*m) ≤ y^2 := by
    have hq : x*(m : ℝ) ≤ (y^2)^2 := by
      calc
        _ ≤ x*y := mul_le_mul_of_nonneg_left hmy hx0.le
        _ = _ := by rw [← hy3]; ring
    simpa [Real.sqrt_sq (show 0 ≤ y^2 by positivity)] using Real.sqrt_le_sqrt hq
  have hfrac : x/(m : ℝ) ≤ 2*y^2 := by
    rw [div_le_iff₀ hm0, ← hy3]
    nlinarith [mul_le_mul_of_nonneg_right (show y ≤ 2*(m : ℝ) by linarith) (sq_nonneg y)]
  let T := Real.log x
  let v := Real.log m
  let u := Real.log y
  let d := (harmonic m : ℝ) - v - gamma
  let e := d - 1/(2*(m : ℝ))
  let r := PiltzLogMoment.moment m - v^2/2 - v/(2*(m : ℝ)) - g
  let q := T-3*v
  have huT : T = 3*u := by
    change Real.log x = 3 * Real.log y
    nth_rw 1 [← hy3]
    simp [Real.log_pow]
  have hlogdiff : 0 ≤ u-v ∧ u-v ≤ 1/(m : ℝ) := by
    constructor
    · exact sub_nonneg.mpr (Real.log_le_log hm0 hmy)
    · have hh := Real.log_le_sub_one_of_pos (x := y/m) (by positivity)
      rw [Real.log_div hy0.ne' hm0.ne'] at hh
      have hq := (div_le_div_iff_of_pos_right hm0).2 hym.le
      rw [add_div,div_self hm0.ne'] at hq
      exact hh.trans (by linarith)
  have hminv : 1/(m : ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hq : 0 ≤ q ∧ q ≤ 1 := by
    dsimp [q]
    constructor <;> linarith [hlogdiff.1,hlogdiff.2]
  have hd : 0 ≤ d ∧ d ≤ 1/(m : ℝ) := harmonic_error (m := m) (by omega)
  have he : |e| ≤ 1/(m : ℝ)^2 := by
    obtain ⟨hl,hu⟩ := PiltzHarmonicCorrected.Hc_bounds (n := m) (by omega)
    have hh : e = PiltzHarmonicCorrected.Hc m - gamma := by
      dsimp [e,d,v,PiltzHarmonicCorrected.Hc]
      ring
    rw [hh,abs_le]
    constructor <;> linarith
  have hrv : |r| ≤ 1/(2*(m : ℝ)) := hg m hm
  have hv0 : 0 ≤ v := Real.log_nonneg hm1
  have hv1 : v ≤ (m : ℝ)-1 := Real.log_le_sub_one_of_pos hm0
  have hslope : |T-2*v-1| ≤ (m : ℝ) := by
    rw [abs_le]
    have heq : T-2*v-1 = v+q-1 := by dsimp [q]; ring
    rw [heq]
    constructor <;> linarith [hq.1,hq.2]
  have hq1 : |q-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hq.1,hq.2]
  have hd2 : |d^2| ≤ 1/(m : ℝ) := by
    rw [abs_of_nonneg (sq_nonneg d)]
    calc
      _ ≤ (1/(m : ℝ))^2 := pow_le_pow_left₀ hd.1 hd.2 2
      _ = 1/(m : ℝ)^2 := by ring
      _ ≤ _ := one_div_le_one_div_of_le hm0 (by nlinarith)
  let p := (T+2*gamma-1)*(harmonic m : ℝ) - PiltzLogMoment.moment m - (harmonic m : ℝ)^2
  let p₁ := (T+2*gamma-1)*(v+gamma) - (v^2/2+g)-(v+gamma)^2
  let p₀ := (T+2*gamma-1)*(u+gamma) - (u^2/2+g)-(u+gamma)^2
  have hpoly : |p-p₀| ≤ 4/(m : ℝ) := by
    have hp : p-p₁ = (q-1)/(2*(m : ℝ))+(T-2*v-1)*e-d^2-r := by
      dsimp [p,p₁,q,e,d,r]
      ring
    have hp₁ : p₁-p₀ = (v-u)*((3/2)*(u-v)-1) := by
      dsimp [p₁,p₀]
      rw [huT]
      ring
    have hfirst : |(q-1)/(2*(m : ℝ))| ≤ 1/(2*(m : ℝ)) := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*(m : ℝ))]
      exact div_le_div_of_nonneg_right hq1 (by positivity)
    have hmid : |(T-2*v-1)*e| ≤ 1/(m : ℝ) := by
      rw [abs_mul]
      calc
        _ ≤ (m : ℝ)*(1/(m : ℝ)^2) := mul_le_mul hslope he (abs_nonneg e) hm0.le
        _ = _ := by field_simp
    have hsecond : |p₁-p₀| ≤ 1/(m : ℝ) := by
      rw [hp₁,abs_mul]
      have h₁ : |v-u| ≤ 1/(m : ℝ) := by rw [abs_sub_comm,abs_of_nonneg hlogdiff.1]; exact hlogdiff.2
      have h₂ : |(3/2)*(u-v)-1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hlogdiff.1,hlogdiff.2]
      simpa using mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity : 0 ≤ 1/(m : ℝ))
    have hfirst' : |p-p₁| ≤ 3/(m : ℝ) := by
      rw [hp]
      calc
        _ ≤ |(q-1)/(2*(m : ℝ))+(T-2*v-1)*e-d^2|+|r| := abs_sub _ _
        _ ≤ (|(q-1)/(2*(m : ℝ))+(T-2*v-1)*e|+|d^2|)+|r| :=
          add_le_add (abs_sub _ _) le_rfl
        _ ≤ (|(q-1)/(2*(m : ℝ))|+|(T-2*v-1)*e|+|d^2|)+|r| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ 1/(2*(m : ℝ))+1/(m : ℝ)+1/(m : ℝ)+1/(2*(m : ℝ)) :=
          add_le_add (add_le_add (add_le_add hfirst hmid) hd2) hrv
        _ = _ := by ring
    rw [show p-p₀ = (p-p₁)+(p₁-p₀) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hfirst' hsecond).trans_eq (by ring))
  have hrewrite : main g x = 3*x*p₀+x := by
    unfold main
    change x*((1/2)*T^2+(3*gamma-1)*T+(1+3*gamma^2-3*gamma-3*g)) = _
    dsimp [p₀]
    rw [huT]
    ring
  have happrox : |count x-(3*x*p+(m : ℝ)^3)| ≤ (6*K+3)*y^2 := by
    exact (finite_error (by linarith) hmx hl hr).trans (by
      calc
        _ ≤ 6*K*y^2+3*y^2 := by gcongr
        _ = _ := by ring)
  have hgap : |(3*x*p+(m : ℝ)^3) - main g x| ≤ 31*y^2 := by
    rw [hrewrite, show 3*x*p+(m : ℝ)^3-(3*x*p₀+x) = 3*x*(p-p₀)+((m : ℝ)^3-x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*x), abs_of_nonpos (by linarith : (m : ℝ)^3-x ≤ 0)]
    calc
      _ ≤ 3*x*(4/(m : ℝ)) + 7*y^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by linarith)
      _ = 12*(x/(m : ℝ)) + 7*y^2 := by ring
      _ ≤ 12*(2*y^2) + 7*y^2 := by gcongr
      _ = _ := by ring
  rw [← hy2, show count x-main g x = (count x-(3*x*p+(m : ℝ)^3)) +
    ((3*x*p+(m : ℝ)^3)-main g x) by ring]
  exact (abs_add_le _ _).trans ((add_le_add happrox hgap).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
theorem classical_two_thirds_endpoint : ∃ (a₂ a₁ a₀ C : ℝ), 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |count x - x*(a₂*(Real.log x)^2+a₁*Real.log x+a₀)| ≤ C*x^((2:ℝ)/3) := by
  obtain ⟨g,hg⟩ := PiltzLogMoment.corrected_moment_error
  let a₀ := 1+3*gamma^2-3*gamma-3*g
  let B := count 27 + 27*((Real.log 27)^2/2 + |3*gamma-1| * Real.log 27 + |a₀|)
  let C := max (6*K+34) B
  have hC : 0 < C := (by positivity : 0 < 6*K+34).trans_le (le_max_left _ _)
  refine ⟨1/2,3*gamma-1,a₀,C,hC,fun x hx ↦ ?_⟩
  change |count x-main g x| ≤ C*x^((2:ℝ)/3)
  by_cases hx' : 27 ≤ x
  · exact (large_error hx' hg).trans (by gcongr; exact le_max_left _ _)
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hxlt : x ≤ 27 := le_of_not_ge hx'
  have hlog := Real.log_le_log (by linarith : (0:ℝ)<x) hxlt
  have hcount : 0 ≤ count x ∧ count x ≤ count 27 := by
    unfold count
    constructor
    · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · apply sum_le_sum_of_subset_of_nonneg
      · exact Icc_subset_Icc_right (Nat.floor_mono hxlt)
      · intro i _ _
        exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hmain : |main g x| ≤ 27*((Real.log 27)^2/2 + |3*gamma-1| * Real.log 27 + |a₀|) := by
    unfold main
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)]
    have hm : |(1/2)*(Real.log x)^2 + (3*gamma-1)*Real.log x + a₀| ≤
        |(1/2)*(Real.log x)^2| + |(3*gamma-1)*Real.log x| + |a₀| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_of_nonneg (by positivity : 0 ≤ (1/2)*(Real.log x)^2),abs_mul,abs_of_pos hl] at hm
    calc
      _ ≤ x*((1/2)*(Real.log x)^2 + |3*gamma-1| * Real.log x + |a₀|) :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ 27*((1/2)*(Real.log 27)^2 + |3*gamma-1| * Real.log 27 + |a₀|) := by gcongr
      _ = _ := by ring
  have hunit : 1 ≤ x^((2:ℝ)/3) := Real.one_le_rpow (by linarith) (by norm_num)
  calc
    _ ≤ B := (abs_sub _ _).trans (add_le_add (by simpa [abs_of_nonneg hcount.1] using hcount.2) hmain)
    _ ≤ C := le_max_right _ _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hunit hC.le

end PiltzSharpEndpoint

set_option pp.fullNames true in
#print axioms PiltzSharpEndpoint.classical_two_thirds_endpoint



open Finset

namespace PiltzPairCount

private theorem pair_card (n : ℕ) (hn : n ≠ 0) :
    ((Icc 1 n ×ˢ Icc 1 n).filter (fun ab : ℕ × ℕ ↦ n % (ab.1*ab.2) = 0)).card =
      ∑ d ∈ n.divisors, d.divisors.card := by
  rw [← card_sigma]
  refine card_bij (fun (ab : ℕ × ℕ) _ ↦ (⟨ab.1*ab.2,ab.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
  · intro ab hab
    obtain ⟨_,hm⟩ := mem_filter.mp hab
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hm,hn⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by
        obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hab).1
        exact mul_ne_zero (by have := (mem_Icc.mp ha).1; omega) (by have := (mem_Icc.mp hb).1; omega)⟩⟩
  · intro ab hab cd hcd h
    have he := Sigma.mk.inj_iff.mp h
    have hfst : ab.1 = cd.1 := eq_of_heq he.2
    have hprod := he.1
    rw [← hfst] at hprod
    have ha := (mem_Icc.mp (mem_product.mp (mem_filter.mp hab).1).1).1
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left (by omega) hprod)
  · rintro ⟨d,a⟩ h
    obtain ⟨hd,ha⟩ := mem_sigma.mp h
    change d ∈ n.divisors at hd
    change a ∈ d.divisors at ha
    have hdn := (Nat.mem_divisors.mp hd).1
    have had := (Nat.mem_divisors.mp ha).1
    have hd0 := Nat.pos_of_mem_divisors hd
    have ha0 := Nat.pos_of_mem_divisors ha
    have hab : a * (d/a) = d := Nat.mul_div_cancel' had
    have hb0 : 0 < d/a := Nat.pos_of_ne_zero fun hh ↦ by
      simp [hh] at hab
      omega
    refine ⟨(a,d/a),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · exact mem_Icc.mpr ⟨ha0,(Nat.le_of_dvd hd0 had).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)⟩
    · exact mem_Icc.mpr ⟨hb0,(Nat.div_le_self _ _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)⟩
    · simpa only [hab] using Nat.mod_eq_zero_of_dvd hdn
    · simp only [hab]

theorem ternary_pair_eq_divisors (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((Icc 1 n ×ˢ Icc 1 n).filter (fun ab : ℕ × ℕ ↦ n % (ab.1 * ab.2) = 0)).card) =
      ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, d.divisors.card := by
  exact sum_congr rfl fun n hn ↦ pair_card n (by have := (mem_Icc.mp hn).1; omega)

end PiltzPairCount

set_option pp.fullNames true in
#print axioms PiltzPairCount.ternary_pair_eq_divisors




namespace SharpBounds

/-- Airtight Mathlib-bound spec: Piltz 3-fold divisor function `d₃(n) = #{(a,b,c) : abc = n}`
    remainder exponent `θ`. There exist polynomial coefficients `a₂, a₁, a₀` and `C > 0`
    such that `|∑_{n ≤ x} d₃(n) - x (a₂ log² x + a₁ log x + a₀)| ≤ C * x^θ * (log x)²` for all `x ≥ 2`. -/
def B22PiltzD3Elem23Bound (θ : ℝ) : Prop :=
  ∃ (a2 a1 a0 C : ℝ), 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    let d3 (n : ℕ) : ℝ :=
      ∑ d ∈ n.divisors, (Nat.divisors d).card
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), d3 n) -
      x * (a2 * (Real.log x) ^ 2 + a1 * Real.log x + a0)| ≤
      C * x ^ θ * (Real.log x) ^ 2

end SharpBounds

namespace SharpBounds

theorem target_bound : B22PiltzD3Elem23Bound (2/3) := by
  obtain ⟨a₂,a₁,a₀,C,hC,h⟩ := PiltzSharpEndpoint.classical_two_thirds_endpoint
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨a₂,a₁,a₀,C/(Real.log 2)^2,div_pos hC (sq_pos_of_pos hl₂),fun x hx ↦ ?_⟩
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
  have hsq := pow_le_pow_left₀ hl₂.le hl 2
  change |PiltzFiniteError.count x - x*(a₂*(Real.log x)^2+a₁*Real.log x+a₀)| ≤ _
  apply (h x hx).trans
  calc
    _ = (C/(Real.log 2)^2)*x^((2:ℝ)/3)*(Real.log 2)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
