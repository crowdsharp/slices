/- CrowdSharp Record #28317 | b12-sum-sigma-error-explicit = 0.51225186094667591 (exact: 51225186094667591/100000000000000000)
   Contributor: CrazyChao (solver)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/su/b12-sum-sigma-error-explicit
   SHA-256: b9a9ea67fbfbe121bba9c25d13d0d8b882087105a0e916912c9eb65b1286b57f
-/


import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all integers `n ≥ 2`,
    `|∑_{k ≤ n} σ(k) - (π² / 12) * n²| ≤ C * n * log n` (`C = 1`). -/
def B12SumSigmaErrorExplicitBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    |(∑ k ∈ Finset.Icc 1 n, ((∑ d ∈ k.divisors, d : ℕ) : ℝ)) -
      (Real.pi ^ 2 / 12) * (n : ℝ) ^ 2| ≤ C * (n : ℝ) * Real.log (n : ℝ)

end SharpBounds

namespace SharpBounds
open Finset ArithmeticFunction Filter
open scoped Topology

private theorem tri_sum (k : ℕ) :
    (∑ j ∈ Ioc 0 k, j) * 2 = k * (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), add_mul, ih]
    ring

private theorem sigma_rows (n : ℕ) :
    2 * (∑ k ∈ Icc 1 n, ((∑ d ∈ k.divisors, d : ℕ) : ℝ)) =
      ∑ j ∈ Icc 1 n, ((n / j : ℕ) : ℝ) * (((n / j : ℕ) : ℝ) + 1) := by
  have eqI (m : ℕ) : Icc 1 m = Ioc 0 m := Icc_succ_left_eq_Ioc 0 m
  rw [eqI, ← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
  norm_cast
  simp_rw [← sigma_one_apply, ← zeta_mul_pow_eq_sigma]
  rw [sum_Ioc_mul_eq_sum_sum, mul_comm, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  simp only [zeta_apply, ne_of_gt (mem_Ioc.mp hj).1, ite_false, one_mul,
    pow_apply, one_ne_zero, false_and, pow_one]
  exact tri_sum _

private theorem basel_tail (n : ℕ) (hn : 0 < n) :
    let B := ∑ j ∈ Icc 1 n, 1 / (j : ℝ)^2
    B + 1 / ((n : ℝ) + 1) ≤ Real.pi^2 / 6 ∧ Real.pi^2 / 6 ≤ B + 1 / (n : ℝ) := by
  let f (k : ℕ) := 1 / (k : ℝ)^2
  let P (k : ℕ) := ∑ j ∈ range (k+1), f j
  have base : P n = ∑ j ∈ Icc 1 n, 1 / (j : ℝ)^2 := by
    have e : range (n+1) = insert 0 (Icc 1 n) := by ext i; simp; omega
    simp [P, e, f]
  dsimp only
  rw [← base]
  have upper (k : ℕ) (hk : n ≤ k) : P k + 1 / (k : ℝ) ≤ P n + 1 / (n : ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have pos : (0:ℝ) < k := by exact_mod_cast hn.trans_le hk
      have step : 1 / ((k:ℝ)+1)^2 + 1/((k:ℝ)+1) ≤ 1/(k:ℝ) := by
        field_simp
        nlinarith
      simpa only [P, sum_range_succ (f := f) (n := k+1), f, Nat.cast_succ] using
        (show P k + f (k+1) + 1/((k:ℝ)+1) ≤ P n + 1/(n:ℝ) by
          simp only [f, Nat.cast_add, Nat.cast_one]
          linarith)
  have lower (k : ℕ) (hk : n ≤ k) : P n + 1/((n:ℝ)+1) ≤ P k + 1/((k:ℝ)+1) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have pos : (0:ℝ) < k+1 := by positivity
      have step (a : ℝ) (ha : 0 < a) : 1/a ≤ 1/a^2 + 1/(a+1) := by
        have hb : 0 < a+1 := by positivity
        field_simp
        nlinarith
      have h := step _ pos
      change _ ≤ (∑ j ∈ range ((k+1)+1), f j) + _
      rw [sum_range_succ]
      change _ ≤ P k + f (k+1) + _
      simp only [f, Nat.cast_succ]
      linarith
  have hP : Tendsto P atTop (𝓝 (Real.pi^2/6)) :=
    hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h0 : Tendsto (fun k : ℕ => 1 / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · apply ge_of_tendsto (by simpa only [add_zero] using hP.add h1)
    exact eventually_atTop.2 ⟨n, lower⟩
  · apply le_of_tendsto (by simpa only [add_zero] using hP.add h0)
    exact eventually_atTop.2 ⟨n, upper⟩

private theorem global_estimate (n : ℕ) (hn : 5 ≤ n) :
    |(∑ k ∈ Icc 1 n, ((∑ d ∈ k.divisors, d : ℕ) : ℝ)) -
      (Real.pi ^ 2 / 12) * (n : ℝ) ^ 2| ≤ (1/2:ℝ) * n * Real.log n := by
  let I := Icc 1 n
  let X (j : ℕ) : ℝ := n / (j:ℝ)
  let Q (j : ℕ) : ℝ := (n / j : ℕ)
  have hn' : 0 < n := by omega
  have hx (j : ℕ) (hj : j ∈ I) : Q j ≤ X j ∧ X j ≤ Q j + 1 := by
    have hj' := (mem_Icc.mp hj).1
    refine ⟨Nat.cast_div_le, (div_le_iff₀ (by exact_mod_cast hj' : (0:ℝ) < j)).2 ?_⟩
    dsimp [Q]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (by omega : 0 < j)).mp (Nat.lt_succ_self (n/j))).le
  have h1 : 1 ∈ I := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have lo := sum_le_sum (s := I) (f := fun j => X j ^ 2 - X j + (if j = 1 then 2*(n:ℝ) else 0))
    (g := fun j => Q j * (Q j + 1)) (by
      intro j hj
      by_cases he : j = 1
      · subst j; simp [X,Q]; ring_nf; rfl
      · rw [ite_eq_right he, add_zero]
        have ⟨a,b⟩ := hx j hj
        have u : 0 ≤ X j := by dsimp [X]; positivity
        have v : 0 ≤ Q j := by dsimp [Q]; positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr b) (add_nonneg u v)])
  have hi := sum_le_sum (s := I) (f := fun j => Q j * (Q j + 1))
    (g := fun j => X j ^ 2 + X j) (by
      intro j hj
      have a := (hx j hj).1
      have hq : 0 ≤ Q j := by dsimp [Q]; positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr a) (add_nonneg (hq.trans a) hq)])
  have xsum : (∑ j ∈ I, X j) = n * (harmonic n : ℝ) := by
    simp only [X, I, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      mul_sum, div_eq_mul_inv]
  have sqsum : (∑ j ∈ I, X j ^ 2) = (n:ℝ)^2 * ∑ j ∈ Icc 1 n, 1 / (j:ℝ)^2 := by
    simp only [X, I, mul_sum, div_eq_mul_inv, mul_pow, inv_pow, one_mul]
  have rows := sigma_rows n
  change 2 * _ = ∑ j ∈ I, Q j * (Q j + 1) at rows
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', ite_eq_left h1, xsum, sqsum,
    ← rows] at lo hi
  obtain ⟨tl,tu⟩ := basel_tail n hn'
  have U := mul_le_mul_of_nonneg_left tu (sq_nonneg (n:ℝ))
  have L := mul_le_mul_of_nonneg_left tl (sq_nonneg (n:ℝ))
  have cancel : (n:ℝ)^2 * (1/(n:ℝ)) = n := by field_simp
  have margin : (5/6:ℝ) * n ≤ (n:ℝ)^2 * (1/((n:ℝ)+1)) := by
    have pos : 0 < (n:ℝ) + 1 := by positivity
    field_simp
    linarith only [show (5:ℝ) ≤ n by exact_mod_cast hn]
  have harmonicHi : (harmonic n : ℝ) ≤ Real.log n + 5/6 := by
    have h := Real.strictAnti_eulerMascheroniSeq'.antitone (show 2 ≤ n by omega)
    simp only [Real.eulerMascheroniSeq', show n ≠ 0 by omega, ite_false, OfNat.ofNat_ne_zero] at h
    have htwo : (harmonic 2 : ℝ) = 3/2 := by norm_num [harmonic, sum_range_succ]
    rw [htwo] at h
    linarith [Real.log_two_gt_d9]
  rw [abs_le]
  constructor
  · rw [mul_add, cancel] at U
    nlinarith only [lo,U,mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · rw [mul_add] at L
    nlinarith only [hi,L,margin,mul_le_mul_of_nonneg_left harmonicHi (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem target_bound : B12SumSigmaErrorExplicitBound (5122518609466759091 / 10^19) := by
  intro n hn
  by_cases h : 5 ≤ n
  · exact (global_estimate n h).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)) (Real.log_natCast_nonneg n))
  -- For n = 2 the leading digit estimates of log 2 lose precision.
  -- Sum positive terms of the atanh series at 1/3.
  have hlog : (6931471805599453094172 / 10^22 : ℝ) ≤ Real.log 2 := by
    have hz := Real.sum_range_le_log_div (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num) 23
    rw [show (1 + 1/3:ℝ) / (1 - 1/3) = 2 by norm_num] at hz
    norm_num [sum_range_succ] at hz
    linarith only [hz]
  have hlo : (3.14159265358979323846:ℝ)^2 < Real.pi^2 := by
    gcongr; exact Real.pi_gt_d20
  have hhi : Real.pi^2 < (3.14159265358979323847:ℝ)^2 := by
    gcongr; exact Real.pi_lt_d20
  have calc_sum (m v : ℕ) (hv : (∑ k ∈ Icc 1 m, ∑ d ∈ k.divisors, d) = v) :
      (∑ k ∈ Icc 1 m, ((∑ d ∈ k.divisors, d : ℕ) : ℝ)) = v := by exact_mod_cast hv
  have hthree : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  interval_cases n
  · rw [calc_sum 2 4 (by decide), abs_le]
    norm_num; constructor <;> linarith
  · rw [calc_sum 3 8 (by decide), abs_le]
    norm_num; constructor <;> linarith
  · rw [calc_sum 4 15 (by decide), abs_le]
    norm_num [hfour]; constructor <;> linarith

end SharpBounds
#print axioms SharpBounds.target_bound
