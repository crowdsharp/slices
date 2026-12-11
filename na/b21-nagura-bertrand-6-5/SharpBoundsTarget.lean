import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21NaguraBertrand65Bound (x₀ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21NaguraBertrand65Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/na/b21-nagura-bertrand-6-5/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Nagura's theorem (1952) — for all `x ≥ x₀`, there is a prime
    in `[x, (6/5) * x]` (exact optimal `x₀ = 25`). -/
def B21NaguraBertrand65Bound (x₀ : ℝ) : Prop :=
  ∀ x : ℝ, x₀ ≤ x →
    ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ (6 / 5 : ℝ) * x

open Finset ArithmeticFunction Real

private noncomputable def logProd (x : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log (n : ℝ)

private noncomputable def weightedLog (x : ℝ) :=
  logProd x - logProd (x / 2) - logProd (x / 3) - logProd (x / 5) + logProd (x / 30)

private noncomputable def naguraA : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

private theorem naguraA_bracket : (92 / 100 : ℝ) ≤ naguraA ∧ naguraA ≤ 922 / 1000 := by
  unfold naguraA
  constructor
  · linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem weightedLog_bounds {x : ℝ} (hx : 30 ≤ x) :
    naguraA * x - 5 * Real.log x ≤ weightedLog x ∧ weightedLog x ≤ naguraA * x + 5 * Real.log x := by
  have h0 : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have h2 : 1 ≤ x / 2 := by linarith
  have h3 : 1 ≤ x / 3 := by linarith
  have h5 : 1 ≤ x / 5 := by linarith
  have h30 : 1 ≤ x / 30 := by linarith
  have log30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = (2 * 3) * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have e (u : ℝ) (hu : 1 ≤ u) : u * Real.log u - u - Real.log u + 1 ≤ logProd u ∧
      logProd u ≤ u * Real.log u - u + Real.log u + 1 :=
    ⟨Real.le_sum_log hu, Real.sum_log_le hu⟩
  rcases e x h1 with ⟨l1, u1⟩
  rcases e (x/2) h2 with ⟨l2, u2⟩
  rcases e (x/3) h3 with ⟨l3, u3⟩
  rcases e (x/5) h5 with ⟨l5, u5⟩
  rcases e (x/30) h30 with ⟨l30, u30⟩
  simp only [Real.log_div h0.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div h0.ne' (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div h0.ne' (by norm_num : (5 : ℝ) ≠ 0),
    Real.log_div h0.ne' (by norm_num : (30 : ℝ) ≠ 0), log30] at l2 u2 l3 u3 l5 u5 l30 u30
  have hlogs := add_le_add (add_le_add (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))
  have hsum : (1 : ℝ) ≤ Real.log 2 + Real.log 3 + Real.log 5 := by linarith
    [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  unfold weightedLog naguraA
  constructor
  · nlinarith only [l1, u2, u3, u5, l30, hsum]
  · nlinarith only [u1, l2, l3, l5, u30, hsum]

private theorem logProd_eq_sum (x : ℝ) :
    logProd x = ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n * (⌊x / n⌋₊ : ℝ) := by
  unfold logProd
  simp_rw [← ArithmeticFunction.log_apply, ← vonMangoldt_mul_zeta]
  rw [sum_Ioc_mul_zeta_eq_sum]
  simp only [Nat.floor_div_natCast]

private theorem logProd_scaled {x d : ℝ} (hx : 0 ≤ x) (hd : 1 ≤ d) :
    logProd (x / d) = ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n * (⌊x / n / d⌋₊ : ℝ) := by
  rw [logProd_eq_sum]
  simp_rw [div_right_comm x d]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.floor_mono (div_le_self hx hd))) ?_
  intro n hn hn'
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast (Finset.mem_Ioc.mp hn).1
  have hn'': x / d < (n : ℝ) := by
    apply (Nat.floor_lt (by positivity : 0 ≤ x / d)).mp
    exact lt_of_not_ge fun h => hn' (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, h⟩)
  have hf : ⌊x / n / d⌋₊ = 0 := by
    rw [div_right_comm x, Nat.floor_eq_zero]
    exact (div_lt_one hn0).mpr hn''
  simp only [hf, Nat.cast_zero, mul_zero]

private def naguraWeightInt (n : ℕ) : ℤ :=
  (n : ℤ) - (n / 2 : ℕ) - (n / 3 : ℕ) - (n / 5 : ℕ) + (n / 30 : ℕ)

private noncomputable def naguraWeight (u : ℝ) : ℝ := (naguraWeightInt ⌊u⌋₊ : ℤ)

private theorem weight_cases (n : ℕ) :
    0 ≤ naguraWeightInt n ∧ naguraWeightInt n ≤ 1 := by
  have hp : naguraWeightInt n = naguraWeightInt (n % 30) := by
    unfold naguraWeightInt
    have h1 : n = n % 30 + 30 * (n / 30) := by omega
    have h2 : n / 2 = (n % 30) / 2 + 15 * (n / 30) := by omega
    have h3 : n / 3 = (n % 30) / 3 + 10 * (n / 30) := by omega
    have h5 : n / 5 = (n % 30) / 5 + 6 * (n / 30) := by omega
    have h30 : (n % 30) / 30 = 0 := by omega
    rw [h2, h3, h5, h30]
    nth_rw 1 [h1]
    push_cast
    ring
  let r : Fin 30 := ⟨n % 30, Nat.mod_lt _ (by decide)⟩
  have h : ∀ m : Fin 30, 0 ≤ naguraWeightInt m.val ∧ naguraWeightInt m.val ≤ 1 := by decide
  rw [hp]
  exact h r

private theorem weight_window {u : ℝ} (hu : (1 ≤ u ∧ u < 6) ∨ (7 ≤ u ∧ u < 10)) :
    naguraWeight u = 1 := by
  have h : (1 ≤ ⌊u⌋₊ ∧ ⌊u⌋₊ < 6) ∨ (7 ≤ ⌊u⌋₊ ∧ ⌊u⌋₊ < 10) := by
    rcases hu with h | h
    · left
      exact ⟨(Nat.le_floor_iff (by linarith)).mpr h.1, (Nat.floor_lt (by linarith)).mpr h.2⟩
    · right
      exact ⟨(Nat.le_floor_iff (by linarith)).mpr h.1, (Nat.floor_lt (by linarith)).mpr h.2⟩
  let k : Fin 10 := ⟨⌊u⌋₊, by omega⟩
  have e : ∀ k : Fin 10, (1 ≤ k.val ∧ k.val < 6) ∨ (7 ≤ k.val ∧ k.val < 10) →
      naguraWeightInt k.val = 1 := by decide
  unfold naguraWeight
  exact_mod_cast e k h

private theorem weightedLog_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    weightedLog x = ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n * naguraWeight (x / n) := by
  unfold weightedLog
  rw [logProd_eq_sum x, logProd_scaled hx (show 1 ≤ (2 : ℝ) by norm_num),
    logProd_scaled hx (show 1 ≤ (3 : ℝ) by norm_num),
    logProd_scaled hx (show 1 ≤ (5 : ℝ) by norm_num),
    logProd_scaled hx (show 1 ≤ (30 : ℝ) by norm_num)]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [naguraWeight, naguraWeightInt, Int.cast_add, Int.cast_sub, Int.cast_natCast,
    Nat.floor_div_ofNat]
  ring

private theorem indicator_psi {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    Chebyshev.psi y = ∑ n ∈ Ioc 0 ⌊x⌋₊, if (n : ℝ) ≤ y then vonMangoldt n else 0 := by
  classical
  unfold Chebyshev.psi
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Ioc, Nat.le_floor_iff hy, Nat.le_floor_iff (hy.trans hyx)]
  constructor
  · rintro ⟨hn, hn'⟩
    exact ⟨⟨hn, hn'.trans hyx⟩, hn'⟩
  · exact fun h => ⟨h.1.1, h.2⟩

private theorem psiLowerImproved {x : ℝ} (hx : 30 ≤ x) :
    naguraA * x - 5 * Real.log x ≤ Chebyshev.psi x := by
  refine (weightedLog_bounds hx).1.trans ?_
  rw [weightedLog_eq_sum (by linarith : 0 ≤ x), Chebyshev.psi]
  apply sum_le_sum
  intro n _
  exact mul_le_of_le_one_right vonMangoldt_nonneg (by
    unfold naguraWeight
    exact_mod_cast (weight_cases ⌊x / n⌋₊).2)

private theorem weightedWindowLower {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) -
      Chebyshev.psi (x / 10) ≤ weightedLog x := by
  classical
  rw [weightedLog_eq_sum hx, Chebyshev.psi,
    indicator_psi (show 0 ≤ x / 6 by positivity) (show x / 6 ≤ x by linarith),
    indicator_psi (show 0 ≤ x / 7 by positivity) (show x / 7 ≤ x by linarith),
    indicator_psi (show 0 ≤ x / 10 by positivity) (show x / 10 ≤ x by linarith)]
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hn).2
  have hnonneg : 0 ≤ vonMangoldt n * naguraWeight (x / n) := by
    apply mul_nonneg vonMangoldt_nonneg
    unfold naguraWeight
    exact_mod_cast (weight_cases ⌊x / n⌋₊).1
  have hfirst (h6 : x / 6 < n) : naguraWeight (x / n) = 1 :=
    weight_window (Or.inl ⟨(le_div_iff₀ hn0).mpr (by simpa using hnx),
      (div_lt_iff₀ hn0).mpr (by linarith)⟩)
  have hsecond (h7 : (n : ℝ) ≤ x / 7) (h10 : x / 10 < n) : naguraWeight (x / n) = 1 :=
    weight_window (Or.inr ⟨(le_div_iff₀ hn0).mpr (by linarith), (div_lt_iff₀ hn0).mpr (by linarith)⟩)

  by_cases h6 : (n : ℝ) ≤ x / 6
  · by_cases h7 : (n : ℝ) ≤ x / 7
    · by_cases h10 : (n : ℝ) ≤ x / 10
      · simpa only [ite_eq_left h6, ite_eq_left h7, ite_eq_left h10, sub_self, zero_add] using hnonneg
      · simp only [ite_eq_left h6, ite_eq_left h7, ite_eq_right h10, hsecond h7 (lt_of_not_ge h10),
          sub_self, zero_add, sub_zero, mul_one, le_refl]
    · have h10 : ¬ (n : ℝ) ≤ x / 10 := by linarith
      simpa only [ite_eq_left h6, ite_eq_right h7, ite_eq_right h10, sub_self, add_zero, sub_zero] using hnonneg
  · have h7 : ¬ (n : ℝ) ≤ x / 7 := by linarith
    have h10 : ¬ (n : ℝ) ≤ x / 10 := by linarith
    simp only [ite_eq_right h6, ite_eq_right h7, ite_eq_right h10, hfirst (lt_of_not_ge h6),
      sub_zero, add_zero, mul_one, le_refl]

private theorem logLeTwoSqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have hlog : Real.log x = 2 * Real.log (√x) := by
    calc
      Real.log x = Real.log ((√x)^2) := congrArg Real.log (Real.sq_sqrt hx.le).symm
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [hlog]
  linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private theorem psi_le_six_mul (x : ℝ) (hx : 0 ≤ x) : Chebyshev.psi x ≤ 6 * x := by
  refine (Chebyshev.psi_le_const_mul_self hx).trans (mul_le_mul_of_nonneg_right ?_ hx)
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num
  linarith only [Real.log_two_lt_d9]

private theorem scaleSqrt {x d c : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (hc : 0 ≤ c)
    (hc' : 1 / d ≤ c ^ 2) : √(x / d) ≤ c * √x := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hx, div_eq_mul_inv,
    mul_comm x]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hc') hx

private theorem psiUpperImproved (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (27 / 25 : ℝ) * x + 100 * √x := by
  by_cases h : x < 210
  · have h1 := psi_le_six_mul x hx
    have hs : √x ≤ 15 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      rw [Real.sq_sqrt hx]
      linarith
    have hs2 := Real.sq_sqrt hx
    have hs3 := mul_nonneg (Real.sqrt_nonneg x) (show 0 ≤ 15 - √x by linarith)
    nlinarith only [h1, hs2, hs3, Real.sqrt_nonneg x]
  have hx0 : 0 < x := by linarith
  have h1 := (weightedWindowLower hx).trans (weightedLog_bounds (by linarith)).2
  have h2 := psiUpperImproved (x/6) (by positivity)
  have h3 := psiUpperImproved (x/10) (by positivity)
  have h4 := psiLowerImproved (x := x/7) (by linarith)
  have hlog := Real.log_le_log (show 0 < x/7 by positivity) (show x/7 ≤ x by linarith)
  have hs6 : √(x / 6) ≤ (41/100 : ℝ) * √x := scaleSqrt hx (by norm_num) (by norm_num) (by norm_num)
  have hs10 : √(x / 10) ≤ (32/100 : ℝ) * √x := scaleSqrt hx (by norm_num) (by norm_num) (by norm_num)
  have ha := mul_le_mul_of_nonneg_right naguraA_bracket.2 hx
  nlinarith only [h1, h2, h3, h4, hlog, logLeTwoSqrt hx0, hs6, hs10, ha,
    Real.sqrt_nonneg x, hx]
termination_by ⌊x⌋₊
decreasing_by
  all_goals
    apply (Nat.floor_lt (by positivity)).mpr
    linarith only [h, Nat.lt_floor_add_one x]

private theorem psi_theta_gap (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 18 * √x := by
  have hp (n : ℕ) (hn : 2 ≤ n) : Chebyshev.psi (x ^ (1 / (n : ℝ))) ≤ 6 * √x := by
    refine (psi_le_six_mul _ (by positivity)).trans ?_
    rw [Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le hx
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [← one_div, ← one_div, ← one_div] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, hp 2 (by decide), hp 3 (by decide), hp 5 (by decide)]

private theorem theta_increase_nagura {x : ℝ} (hx : 100000000 ≤ x) :
    Chebyshev.theta x < Chebyshev.theta ((6/5 : ℝ) * x) := by
  let y : ℝ := (6/5 : ℝ) * x
  have hx0 : 0 ≤ x := by linarith
  have hy : 30 ≤ y := by dsimp [y]; linarith
  have hy0 : 0 < y := by linarith
  have hU := (Chebyshev.theta_le_psi x).trans (psiUpperImproved x hx0)
  have hl := psiLowerImproved hy
  have ha := mul_le_mul_of_nonneg_right naguraA_bracket.1 hy0.le
  have hg := psi_theta_gap y (by linarith)
  have hlog := logLeTwoSqrt hy0
  have hyy : √y ≤ (11/10 : ℝ) * √x := by
    dsimp [y]
    rw [show (6/5 : ℝ) * x = x / (5/6 : ℝ) by ring]
    exact scaleSqrt hx0 (by norm_num) (by norm_num) (by norm_num)
  have hs : 10000 ≤ √x := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hx0]
    norm_num
    exact hx
  have hsq := Real.sq_sqrt hx0
  have hprod := mul_nonneg (show 0 ≤ √x - 10000 by linarith) (Real.sqrt_nonneg x)
  dsimp only [y] at *
  nlinarith only [hU, hl, ha, hg, hlog, hyy, hs, hsq, hprod]

private def HasNaguraPrime (s : ℝ) : Prop :=
  ∀ x : ℝ, s ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (6 / 5 : ℝ) * x

private theorem naguraTail : HasNaguraPrime 100000000 := by
  classical
  intro x hx
  let y := (6/5 : ℝ) * x
  have hx0 : 0 ≤ x := by linarith
  have hxy : x ≤ y := by dsimp [y]; linarith
  have h := theta_increase_nagura hx
  by_contra absent
  have heq : ((Icc 0 ⌊x⌋₊).filter Nat.Prime) = ((Icc 0 ⌊y⌋₊).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.le_floor_iff hx0, Nat.le_floor_iff (hx0.trans hxy)]
    constructor
    · rintro ⟨⟨hp2, hpx⟩, hp⟩
      exact ⟨⟨hp2, hpx.trans hxy⟩, hp⟩
    · rintro ⟨⟨hp2, hpy⟩, hp⟩
      have hpx : (p : ℝ) ≤ x := le_of_not_gt fun hxp => absent ⟨p, hp, hxp, hpy⟩
      exact ⟨⟨hp2, hpx⟩, hp⟩
  change Chebyshev.theta x < Chebyshev.theta y at h
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, heq] at h
  exact lt_irrefl _ h

private theorem lowerNaguraStep {a p : ℕ} (hp : Nat.Prime p)
    (h : (p : ℝ) ≤ (6 / 5 : ℝ) * a) (hnext : HasNaguraPrime p) :
    HasNaguraPrime a := by
  intro x hx
  by_cases hxp : x < p
  · exact ⟨p, hp, hxp, h.trans (mul_le_mul_of_nonneg_left hx (by norm_num))⟩
  · exact hnext x (le_of_not_gt hxp)

private theorem nagura_from_112189457 : HasNaguraPrime 112189457 := by
  intro x hx
  exact naguraTail x (by linarith)

private theorem nagura_from_93491221 : HasNaguraPrime 93491221 :=
  lowerNaguraStep (a := 93491221) (p := 112189457) (by norm_num) (by norm_num) nagura_from_112189457

private theorem nagura_from_77909357 : HasNaguraPrime 77909357 :=
  lowerNaguraStep (a := 77909357) (p := 93491221) (by norm_num) (by norm_num) nagura_from_93491221

private theorem nagura_from_64924481 : HasNaguraPrime 64924481 :=
  lowerNaguraStep (a := 64924481) (p := 77909357) (by norm_num) (by norm_num) nagura_from_77909357

private theorem nagura_from_54103739 : HasNaguraPrime 54103739 :=
  lowerNaguraStep (a := 54103739) (p := 64924481) (by norm_num) (by norm_num) nagura_from_64924481

private theorem nagura_from_45086453 : HasNaguraPrime 45086453 :=
  lowerNaguraStep (a := 45086453) (p := 54103739) (by norm_num) (by norm_num) nagura_from_54103739

private theorem nagura_from_37572053 : HasNaguraPrime 37572053 :=
  lowerNaguraStep (a := 37572053) (p := 45086453) (by norm_num) (by norm_num) nagura_from_45086453

private theorem nagura_from_31310047 : HasNaguraPrime 31310047 :=
  lowerNaguraStep (a := 31310047) (p := 37572053) (by norm_num) (by norm_num) nagura_from_37572053

private theorem nagura_from_26091727 : HasNaguraPrime 26091727 :=
  lowerNaguraStep (a := 26091727) (p := 31310047) (by norm_num) (by norm_num) nagura_from_31310047

private theorem nagura_from_21743131 : HasNaguraPrime 21743131 :=
  lowerNaguraStep (a := 21743131) (p := 26091727) (by norm_num) (by norm_num) nagura_from_26091727

private theorem nagura_from_18119291 : HasNaguraPrime 18119291 :=
  lowerNaguraStep (a := 18119291) (p := 21743131) (by norm_num) (by norm_num) nagura_from_21743131

private theorem nagura_from_15099419 : HasNaguraPrime 15099419 :=
  lowerNaguraStep (a := 15099419) (p := 18119291) (by norm_num) (by norm_num) nagura_from_18119291

private theorem nagura_from_12582853 : HasNaguraPrime 12582853 :=
  lowerNaguraStep (a := 12582853) (p := 15099419) (by norm_num) (by norm_num) nagura_from_15099419

private theorem nagura_from_10485721 : HasNaguraPrime 10485721 :=
  lowerNaguraStep (a := 10485721) (p := 12582853) (by norm_num) (by norm_num) nagura_from_12582853

private theorem nagura_from_8738101 : HasNaguraPrime 8738101 :=
  lowerNaguraStep (a := 8738101) (p := 10485721) (by norm_num) (by norm_num) nagura_from_10485721

private theorem nagura_from_7281751 : HasNaguraPrime 7281751 :=
  lowerNaguraStep (a := 7281751) (p := 8738101) (by norm_num) (by norm_num) nagura_from_8738101

private theorem nagura_from_6068137 : HasNaguraPrime 6068137 :=
  lowerNaguraStep (a := 6068137) (p := 7281751) (by norm_num) (by norm_num) nagura_from_7281751

private theorem nagura_from_5056781 : HasNaguraPrime 5056781 :=
  lowerNaguraStep (a := 5056781) (p := 6068137) (by norm_num) (by norm_num) nagura_from_6068137

private theorem nagura_from_4214009 : HasNaguraPrime 4214009 :=
  lowerNaguraStep (a := 4214009) (p := 5056781) (by norm_num) (by norm_num) nagura_from_5056781

private theorem nagura_from_3511693 : HasNaguraPrime 3511693 :=
  lowerNaguraStep (a := 3511693) (p := 4214009) (by norm_num) (by norm_num) nagura_from_4214009

private theorem nagura_from_2926421 : HasNaguraPrime 2926421 :=
  lowerNaguraStep (a := 2926421) (p := 3511693) (by norm_num) (by norm_num) nagura_from_3511693

private theorem nagura_from_2438693 : HasNaguraPrime 2438693 :=
  lowerNaguraStep (a := 2438693) (p := 2926421) (by norm_num) (by norm_num) nagura_from_2926421

private theorem nagura_from_2032253 : HasNaguraPrime 2032253 :=
  lowerNaguraStep (a := 2032253) (p := 2438693) (by norm_num) (by norm_num) nagura_from_2438693

private theorem nagura_from_1693553 : HasNaguraPrime 1693553 :=
  lowerNaguraStep (a := 1693553) (p := 2032253) (by norm_num) (by norm_num) nagura_from_2032253

private theorem nagura_from_1411297 : HasNaguraPrime 1411297 :=
  lowerNaguraStep (a := 1411297) (p := 1693553) (by norm_num) (by norm_num) nagura_from_1693553

private theorem nagura_from_1176089 : HasNaguraPrime 1176089 :=
  lowerNaguraStep (a := 1176089) (p := 1411297) (by norm_num) (by norm_num) nagura_from_1411297

private theorem nagura_from_980081 : HasNaguraPrime 980081 :=
  lowerNaguraStep (a := 980081) (p := 1176089) (by norm_num) (by norm_num) nagura_from_1176089

private theorem nagura_from_816743 : HasNaguraPrime 816743 :=
  lowerNaguraStep (a := 816743) (p := 980081) (by norm_num) (by norm_num) nagura_from_980081

private theorem nagura_from_680633 : HasNaguraPrime 680633 :=
  lowerNaguraStep (a := 680633) (p := 816743) (by norm_num) (by norm_num) nagura_from_816743

private theorem nagura_from_567209 : HasNaguraPrime 567209 :=
  lowerNaguraStep (a := 567209) (p := 680633) (by norm_num) (by norm_num) nagura_from_680633

private theorem nagura_from_472711 : HasNaguraPrime 472711 :=
  lowerNaguraStep (a := 472711) (p := 567209) (by norm_num) (by norm_num) nagura_from_567209

private theorem nagura_from_393931 : HasNaguraPrime 393931 :=
  lowerNaguraStep (a := 393931) (p := 472711) (by norm_num) (by norm_num) nagura_from_472711

private theorem nagura_from_328277 : HasNaguraPrime 328277 :=
  lowerNaguraStep (a := 328277) (p := 393931) (by norm_num) (by norm_num) nagura_from_393931

private theorem nagura_from_273569 : HasNaguraPrime 273569 :=
  lowerNaguraStep (a := 273569) (p := 328277) (by norm_num) (by norm_num) nagura_from_328277

private theorem nagura_from_227977 : HasNaguraPrime 227977 :=
  lowerNaguraStep (a := 227977) (p := 273569) (by norm_num) (by norm_num) nagura_from_273569

private theorem nagura_from_189989 : HasNaguraPrime 189989 :=
  lowerNaguraStep (a := 189989) (p := 227977) (by norm_num) (by norm_num) nagura_from_227977

private theorem nagura_from_158329 : HasNaguraPrime 158329 :=
  lowerNaguraStep (a := 158329) (p := 189989) (by norm_num) (by norm_num) nagura_from_189989

private theorem nagura_from_131947 : HasNaguraPrime 131947 :=
  lowerNaguraStep (a := 131947) (p := 158329) (by norm_num) (by norm_num) nagura_from_158329

private theorem nagura_from_109961 : HasNaguraPrime 109961 :=
  lowerNaguraStep (a := 109961) (p := 131947) (by norm_num) (by norm_num) nagura_from_131947

private theorem nagura_from_91639 : HasNaguraPrime 91639 :=
  lowerNaguraStep (a := 91639) (p := 109961) (by norm_num) (by norm_num) nagura_from_109961

private theorem nagura_from_76387 : HasNaguraPrime 76387 :=
  lowerNaguraStep (a := 76387) (p := 91639) (by norm_num) (by norm_num) nagura_from_91639

private theorem nagura_from_63659 : HasNaguraPrime 63659 :=
  lowerNaguraStep (a := 63659) (p := 76387) (by norm_num) (by norm_num) nagura_from_76387

private theorem nagura_from_53051 : HasNaguraPrime 53051 :=
  lowerNaguraStep (a := 53051) (p := 63659) (by norm_num) (by norm_num) nagura_from_63659

private theorem nagura_from_44221 : HasNaguraPrime 44221 :=
  lowerNaguraStep (a := 44221) (p := 53051) (by norm_num) (by norm_num) nagura_from_53051

private theorem nagura_from_36871 : HasNaguraPrime 36871 :=
  lowerNaguraStep (a := 36871) (p := 44221) (by norm_num) (by norm_num) nagura_from_44221

private theorem nagura_from_30727 : HasNaguraPrime 30727 :=
  lowerNaguraStep (a := 30727) (p := 36871) (by norm_num) (by norm_num) nagura_from_36871

private theorem nagura_from_25609 : HasNaguraPrime 25609 :=
  lowerNaguraStep (a := 25609) (p := 30727) (by norm_num) (by norm_num) nagura_from_30727

private theorem nagura_from_21347 : HasNaguraPrime 21347 :=
  lowerNaguraStep (a := 21347) (p := 25609) (by norm_num) (by norm_num) nagura_from_25609

private theorem nagura_from_17807 : HasNaguraPrime 17807 :=
  lowerNaguraStep (a := 17807) (p := 21347) (by norm_num) (by norm_num) nagura_from_21347

private theorem nagura_from_14851 : HasNaguraPrime 14851 :=
  lowerNaguraStep (a := 14851) (p := 17807) (by norm_num) (by norm_num) nagura_from_17807

private theorem nagura_from_12379 : HasNaguraPrime 12379 :=
  lowerNaguraStep (a := 12379) (p := 14851) (by norm_num) (by norm_num) nagura_from_14851

private theorem nagura_from_10321 : HasNaguraPrime 10321 :=
  lowerNaguraStep (a := 10321) (p := 12379) (by norm_num) (by norm_num) nagura_from_12379

private theorem nagura_from_8609 : HasNaguraPrime 8609 :=
  lowerNaguraStep (a := 8609) (p := 10321) (by norm_num) (by norm_num) nagura_from_10321

private theorem nagura_from_7177 : HasNaguraPrime 7177 :=
  lowerNaguraStep (a := 7177) (p := 8609) (by norm_num) (by norm_num) nagura_from_8609

private theorem nagura_from_5981 : HasNaguraPrime 5981 :=
  lowerNaguraStep (a := 5981) (p := 7177) (by norm_num) (by norm_num) nagura_from_7177

private theorem nagura_from_4987 : HasNaguraPrime 4987 :=
  lowerNaguraStep (a := 4987) (p := 5981) (by norm_num) (by norm_num) nagura_from_5981

private theorem nagura_from_4159 : HasNaguraPrime 4159 :=
  lowerNaguraStep (a := 4159) (p := 4987) (by norm_num) (by norm_num) nagura_from_4987

private theorem nagura_from_3469 : HasNaguraPrime 3469 :=
  lowerNaguraStep (a := 3469) (p := 4159) (by norm_num) (by norm_num) nagura_from_4159

private theorem nagura_from_2903 : HasNaguraPrime 2903 :=
  lowerNaguraStep (a := 2903) (p := 3469) (by norm_num) (by norm_num) nagura_from_3469

private theorem nagura_from_2423 : HasNaguraPrime 2423 :=
  lowerNaguraStep (a := 2423) (p := 2903) (by norm_num) (by norm_num) nagura_from_2903

private theorem nagura_from_2029 : HasNaguraPrime 2029 :=
  lowerNaguraStep (a := 2029) (p := 2423) (by norm_num) (by norm_num) nagura_from_2423

private theorem nagura_from_1699 : HasNaguraPrime 1699 :=
  lowerNaguraStep (a := 1699) (p := 2029) (by norm_num) (by norm_num) nagura_from_2029

private theorem nagura_from_1423 : HasNaguraPrime 1423 :=
  lowerNaguraStep (a := 1423) (p := 1699) (by norm_num) (by norm_num) nagura_from_1699

private theorem nagura_from_1187 : HasNaguraPrime 1187 :=
  lowerNaguraStep (a := 1187) (p := 1423) (by norm_num) (by norm_num) nagura_from_1423

private theorem nagura_from_991 : HasNaguraPrime 991 :=
  lowerNaguraStep (a := 991) (p := 1187) (by norm_num) (by norm_num) nagura_from_1187

private theorem nagura_from_829 : HasNaguraPrime 829 :=
  lowerNaguraStep (a := 829) (p := 991) (by norm_num) (by norm_num) nagura_from_991

private theorem nagura_from_691 : HasNaguraPrime 691 :=
  lowerNaguraStep (a := 691) (p := 829) (by norm_num) (by norm_num) nagura_from_829

private theorem nagura_from_577 : HasNaguraPrime 577 :=
  lowerNaguraStep (a := 577) (p := 691) (by norm_num) (by norm_num) nagura_from_691

private theorem nagura_from_487 : HasNaguraPrime 487 :=
  lowerNaguraStep (a := 487) (p := 577) (by norm_num) (by norm_num) nagura_from_577

private theorem nagura_from_409 : HasNaguraPrime 409 :=
  lowerNaguraStep (a := 409) (p := 487) (by norm_num) (by norm_num) nagura_from_487

private theorem nagura_from_349 : HasNaguraPrime 349 :=
  lowerNaguraStep (a := 349) (p := 409) (by norm_num) (by norm_num) nagura_from_409

private theorem nagura_from_293 : HasNaguraPrime 293 :=
  lowerNaguraStep (a := 293) (p := 349) (by norm_num) (by norm_num) nagura_from_349

private theorem nagura_from_251 : HasNaguraPrime 251 :=
  lowerNaguraStep (a := 251) (p := 293) (by norm_num) (by norm_num) nagura_from_293

private theorem nagura_from_211 : HasNaguraPrime 211 :=
  lowerNaguraStep (a := 211) (p := 251) (by norm_num) (by norm_num) nagura_from_251

private theorem nagura_from_181 : HasNaguraPrime 181 :=
  lowerNaguraStep (a := 181) (p := 211) (by norm_num) (by norm_num) nagura_from_211

private theorem nagura_from_157 : HasNaguraPrime 157 :=
  lowerNaguraStep (a := 157) (p := 181) (by norm_num) (by norm_num) nagura_from_181

private theorem nagura_from_131 : HasNaguraPrime 131 :=
  lowerNaguraStep (a := 131) (p := 157) (by norm_num) (by norm_num) nagura_from_157

private theorem nagura_from_113 : HasNaguraPrime 113 :=
  lowerNaguraStep (a := 113) (p := 131) (by norm_num) (by norm_num) nagura_from_131

private theorem nagura_from_97 : HasNaguraPrime 97 :=
  lowerNaguraStep (a := 97) (p := 113) (by norm_num) (by norm_num) nagura_from_113

private theorem nagura_from_83 : HasNaguraPrime 83 :=
  lowerNaguraStep (a := 83) (p := 97) (by norm_num) (by norm_num) nagura_from_97

private theorem nagura_from_73 : HasNaguraPrime 73 :=
  lowerNaguraStep (a := 73) (p := 83) (by norm_num) (by norm_num) nagura_from_83

private theorem nagura_from_61 : HasNaguraPrime 61 :=
  lowerNaguraStep (a := 61) (p := 73) (by norm_num) (by norm_num) nagura_from_73

private theorem nagura_from_53 : HasNaguraPrime 53 :=
  lowerNaguraStep (a := 53) (p := 61) (by norm_num) (by norm_num) nagura_from_61

private theorem nagura_from_47 : HasNaguraPrime 47 :=
  lowerNaguraStep (a := 47) (p := 53) (by norm_num) (by norm_num) nagura_from_53

private theorem nagura_from_43 : HasNaguraPrime 43 :=
  lowerNaguraStep (a := 43) (p := 47) (by norm_num) (by norm_num) nagura_from_47

private theorem nagura_from_37 : HasNaguraPrime 37 :=
  lowerNaguraStep (a := 37) (p := 43) (by norm_num) (by norm_num) nagura_from_43

private theorem nagura_from_31 : HasNaguraPrime 31 :=
  lowerNaguraStep (a := 31) (p := 37) (by norm_num) (by norm_num) nagura_from_37

private theorem nagura_from_29 : HasNaguraPrime 29 :=
  lowerNaguraStep (a := 29) (p := 31) (by norm_num) (by norm_num) nagura_from_31

private theorem nagura_from_25 : HasNaguraPrime 25 :=
  lowerNaguraStep (a := 25) (p := 29) (by norm_num) (by norm_num) nagura_from_29

private theorem nagura_exact_onset : HasNaguraPrime (145 / 6) := by
  intro x hx
  by_cases h : 25 ≤ x
  · exact nagura_from_25 x h
  · have hlt : x < 25 := lt_of_not_ge h
    exact ⟨29, by norm_num, by norm_num; linarith, by norm_num; linarith⟩

private theorem nagura_no_earlier_onset {s : ℝ} (hs : s < 145 / 6) :
    ¬ (∀ x : ℝ, s ≤ x → ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ (6 / 5 : ℝ) * x) := by
  intro h
  let x := max s 24
  obtain ⟨p, hp, hlo, hhi⟩ := h x (le_max_left _ _)
  have h24 : (24 : ℝ) ≤ x := le_max_right _ _
  have hlo' : (24 : ℕ) ≤ p := by exact_mod_cast h24.trans hlo
  have hx : x < (145 / 6 : ℝ) := max_lt hs (by norm_num)
  have hhi' : p < 29 := by
    have hp' : (p : ℝ) < 29 := by linarith only [hhi, hx]
    exact_mod_cast hp'
  interval_cases p <;> norm_num at hp

theorem target_bound : B21NaguraBertrand65Bound (145/6) := by
  intro x hx
  obtain ⟨p, hp, hxp, hpx⟩ := nagura_exact_onset x hx
  exact ⟨p, hp, hxp.le, hpx⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
