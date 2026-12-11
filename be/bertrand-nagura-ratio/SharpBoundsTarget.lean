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
   Locked Predicate: SharpBounds.BertrandNaguraRatioBound (ε : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BertrandNaguraRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/bertrand-nagura-ratio/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all real `x ≥ 25`, there exists a prime `p` in `[x, (1 + ε) x]`
    (Nagura 1952 proved `ε = 1/5`). -/
def BertrandNaguraRatioBound (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x : ℝ, 25 ≤ x → ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ (1 + ε) * x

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
    Chebyshev.theta x < Chebyshev.theta ((37/31 : ℝ) * x) := by
  let y : ℝ := (37/31 : ℝ) * x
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
    rw [show (37/31 : ℝ) * x = x / (31/37 : ℝ) by ring]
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
  ∀ x : ℝ, s ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (37 / 31 : ℝ) * x

private theorem naguraTail : HasNaguraPrime 100000000 := by
  classical
  intro x hx
  let y := (37/31 : ℝ) * x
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
    (h : (p : ℝ) ≤ (37 / 31 : ℝ) * a) (hnext : HasNaguraPrime p) :
    HasNaguraPrime a := by
  intro x hx
  by_cases hxp : x < p
  · exact ⟨p, hp, hxp, h.trans (mul_le_mul_of_nonneg_left hx (by norm_num))⟩
  · exact hnext x (le_of_not_gt hxp)


private theorem nagura_from_110313923 : HasNaguraPrime 110313923 := by
  intro x hx
  exact naguraTail x (by linarith)

private theorem nagura_from_92425199 : HasNaguraPrime 92425199 :=
  lowerNaguraStep (a := 92425199) (p := 110313923) (by norm_num) (by norm_num) nagura_from_110313923

private theorem nagura_from_77437333 : HasNaguraPrime 77437333 :=
  lowerNaguraStep (a := 77437333) (p := 92425199) (by norm_num) (by norm_num) nagura_from_92425199

private theorem nagura_from_64879963 : HasNaguraPrime 64879963 :=
  lowerNaguraStep (a := 64879963) (p := 77437333) (by norm_num) (by norm_num) nagura_from_77437333

private theorem nagura_from_54358937 : HasNaguraPrime 54358937 :=
  lowerNaguraStep (a := 54358937) (p := 64879963) (by norm_num) (by norm_num) nagura_from_64879963

private theorem nagura_from_45543983 : HasNaguraPrime 45543983 :=
  lowerNaguraStep (a := 45543983) (p := 54358937) (by norm_num) (by norm_num) nagura_from_54358937

private theorem nagura_from_38158481 : HasNaguraPrime 38158481 :=
  lowerNaguraStep (a := 38158481) (p := 45543983) (by norm_num) (by norm_num) nagura_from_45543983

private theorem nagura_from_31970633 : HasNaguraPrime 31970633 :=
  lowerNaguraStep (a := 31970633) (p := 38158481) (by norm_num) (by norm_num) nagura_from_38158481

private theorem nagura_from_26786209 : HasNaguraPrime 26786209 :=
  lowerNaguraStep (a := 26786209) (p := 31970633) (by norm_num) (by norm_num) nagura_from_31970633

private theorem nagura_from_22442513 : HasNaguraPrime 22442513 :=
  lowerNaguraStep (a := 22442513) (p := 26786209) (by norm_num) (by norm_num) nagura_from_26786209

private theorem nagura_from_18803219 : HasNaguraPrime 18803219 :=
  lowerNaguraStep (a := 18803219) (p := 22442513) (by norm_num) (by norm_num) nagura_from_22442513

private theorem nagura_from_15754049 : HasNaguraPrime 15754049 :=
  lowerNaguraStep (a := 15754049) (p := 18803219) (by norm_num) (by norm_num) nagura_from_18803219

private theorem nagura_from_13199341 : HasNaguraPrime 13199341 :=
  lowerNaguraStep (a := 13199341) (p := 15754049) (by norm_num) (by norm_num) nagura_from_15754049

private theorem nagura_from_11058911 : HasNaguraPrime 11058911 :=
  lowerNaguraStep (a := 11058911) (p := 13199341) (by norm_num) (by norm_num) nagura_from_13199341

private theorem nagura_from_9265579 : HasNaguraPrime 9265579 :=
  lowerNaguraStep (a := 9265579) (p := 11058911) (by norm_num) (by norm_num) nagura_from_11058911

private theorem nagura_from_7763053 : HasNaguraPrime 7763053 :=
  lowerNaguraStep (a := 7763053) (p := 9265579) (by norm_num) (by norm_num) nagura_from_9265579

private theorem nagura_from_6504181 : HasNaguraPrime 6504181 :=
  lowerNaguraStep (a := 6504181) (p := 7763053) (by norm_num) (by norm_num) nagura_from_7763053

private theorem nagura_from_5449453 : HasNaguraPrime 5449453 :=
  lowerNaguraStep (a := 5449453) (p := 6504181) (by norm_num) (by norm_num) nagura_from_6504181

private theorem nagura_from_4565761 : HasNaguraPrime 4565761 :=
  lowerNaguraStep (a := 4565761) (p := 5449453) (by norm_num) (by norm_num) nagura_from_5449453

private theorem nagura_from_3825421 : HasNaguraPrime 3825421 :=
  lowerNaguraStep (a := 3825421) (p := 4565761) (by norm_num) (by norm_num) nagura_from_4565761

private theorem nagura_from_3205087 : HasNaguraPrime 3205087 :=
  lowerNaguraStep (a := 3205087) (p := 3825421) (by norm_num) (by norm_num) nagura_from_3825421

private theorem nagura_from_2685383 : HasNaguraPrime 2685383 :=
  lowerNaguraStep (a := 2685383) (p := 3205087) (by norm_num) (by norm_num) nagura_from_3205087

private theorem nagura_from_2249921 : HasNaguraPrime 2249921 :=
  lowerNaguraStep (a := 2249921) (p := 2685383) (by norm_num) (by norm_num) nagura_from_2685383

private theorem nagura_from_1885069 : HasNaguraPrime 1885069 :=
  lowerNaguraStep (a := 1885069) (p := 2249921) (by norm_num) (by norm_num) nagura_from_2249921

private theorem nagura_from_1579429 : HasNaguraPrime 1579429 :=
  lowerNaguraStep (a := 1579429) (p := 1885069) (by norm_num) (by norm_num) nagura_from_1885069

private theorem nagura_from_1323307 : HasNaguraPrime 1323307 :=
  lowerNaguraStep (a := 1323307) (p := 1579429) (by norm_num) (by norm_num) nagura_from_1579429

private theorem nagura_from_1108717 : HasNaguraPrime 1108717 :=
  lowerNaguraStep (a := 1108717) (p := 1323307) (by norm_num) (by norm_num) nagura_from_1323307

private theorem nagura_from_928933 : HasNaguraPrime 928933 :=
  lowerNaguraStep (a := 928933) (p := 1108717) (by norm_num) (by norm_num) nagura_from_1108717

private theorem nagura_from_778333 : HasNaguraPrime 778333 :=
  lowerNaguraStep (a := 778333) (p := 928933) (by norm_num) (by norm_num) nagura_from_928933

private theorem nagura_from_652121 : HasNaguraPrime 652121 :=
  lowerNaguraStep (a := 652121) (p := 778333) (by norm_num) (by norm_num) nagura_from_778333

private theorem nagura_from_546391 : HasNaguraPrime 546391 :=
  lowerNaguraStep (a := 546391) (p := 652121) (by norm_num) (by norm_num) nagura_from_652121

private theorem nagura_from_457829 : HasNaguraPrime 457829 :=
  lowerNaguraStep (a := 457829) (p := 546391) (by norm_num) (by norm_num) nagura_from_546391

private theorem nagura_from_383587 : HasNaguraPrime 383587 :=
  lowerNaguraStep (a := 383587) (p := 457829) (by norm_num) (by norm_num) nagura_from_457829

private theorem nagura_from_321397 : HasNaguraPrime 321397 :=
  lowerNaguraStep (a := 321397) (p := 383587) (by norm_num) (by norm_num) nagura_from_383587

private theorem nagura_from_269281 : HasNaguraPrime 269281 :=
  lowerNaguraStep (a := 269281) (p := 321397) (by norm_num) (by norm_num) nagura_from_321397

private theorem nagura_from_225637 : HasNaguraPrime 225637 :=
  lowerNaguraStep (a := 225637) (p := 269281) (by norm_num) (by norm_num) nagura_from_269281

private theorem nagura_from_189067 : HasNaguraPrime 189067 :=
  lowerNaguraStep (a := 189067) (p := 225637) (by norm_num) (by norm_num) nagura_from_225637

private theorem nagura_from_158449 : HasNaguraPrime 158449 :=
  lowerNaguraStep (a := 158449) (p := 189067) (by norm_num) (by norm_num) nagura_from_189067

private theorem nagura_from_132757 : HasNaguraPrime 132757 :=
  lowerNaguraStep (a := 132757) (p := 158449) (by norm_num) (by norm_num) nagura_from_158449

private theorem nagura_from_111229 : HasNaguraPrime 111229 :=
  lowerNaguraStep (a := 111229) (p := 132757) (by norm_num) (by norm_num) nagura_from_132757

private theorem nagura_from_93199 : HasNaguraPrime 93199 :=
  lowerNaguraStep (a := 93199) (p := 111229) (by norm_num) (by norm_num) nagura_from_111229

private theorem nagura_from_78101 : HasNaguraPrime 78101 :=
  lowerNaguraStep (a := 78101) (p := 93199) (by norm_num) (by norm_num) nagura_from_93199

private theorem nagura_from_65437 : HasNaguraPrime 65437 :=
  lowerNaguraStep (a := 65437) (p := 78101) (by norm_num) (by norm_num) nagura_from_78101

private theorem nagura_from_54833 : HasNaguraPrime 54833 :=
  lowerNaguraStep (a := 54833) (p := 65437) (by norm_num) (by norm_num) nagura_from_65437

private theorem nagura_from_45949 : HasNaguraPrime 45949 :=
  lowerNaguraStep (a := 45949) (p := 54833) (by norm_num) (by norm_num) nagura_from_54833

private theorem nagura_from_38501 : HasNaguraPrime 38501 :=
  lowerNaguraStep (a := 38501) (p := 45949) (by norm_num) (by norm_num) nagura_from_45949

private theorem nagura_from_32261 : HasNaguraPrime 32261 :=
  lowerNaguraStep (a := 32261) (p := 38501) (by norm_num) (by norm_num) nagura_from_38501

private theorem nagura_from_27031 : HasNaguraPrime 27031 :=
  lowerNaguraStep (a := 27031) (p := 32261) (by norm_num) (by norm_num) nagura_from_32261

private theorem nagura_from_22651 : HasNaguraPrime 22651 :=
  lowerNaguraStep (a := 22651) (p := 27031) (by norm_num) (by norm_num) nagura_from_27031

private theorem nagura_from_18979 : HasNaguraPrime 18979 :=
  lowerNaguraStep (a := 18979) (p := 22651) (by norm_num) (by norm_num) nagura_from_22651

private theorem nagura_from_15919 : HasNaguraPrime 15919 :=
  lowerNaguraStep (a := 15919) (p := 18979) (by norm_num) (by norm_num) nagura_from_18979

private theorem nagura_from_13339 : HasNaguraPrime 13339 :=
  lowerNaguraStep (a := 13339) (p := 15919) (by norm_num) (by norm_num) nagura_from_15919

private theorem nagura_from_11197 : HasNaguraPrime 11197 :=
  lowerNaguraStep (a := 11197) (p := 13339) (by norm_num) (by norm_num) nagura_from_13339

private theorem nagura_from_9391 : HasNaguraPrime 9391 :=
  lowerNaguraStep (a := 9391) (p := 11197) (by norm_num) (by norm_num) nagura_from_11197

private theorem nagura_from_7873 : HasNaguraPrime 7873 :=
  lowerNaguraStep (a := 7873) (p := 9391) (by norm_num) (by norm_num) nagura_from_9391

private theorem nagura_from_6599 : HasNaguraPrime 6599 :=
  lowerNaguraStep (a := 6599) (p := 7873) (by norm_num) (by norm_num) nagura_from_7873

private theorem nagura_from_5531 : HasNaguraPrime 5531 :=
  lowerNaguraStep (a := 5531) (p := 6599) (by norm_num) (by norm_num) nagura_from_6599

private theorem nagura_from_4639 : HasNaguraPrime 4639 :=
  lowerNaguraStep (a := 4639) (p := 5531) (by norm_num) (by norm_num) nagura_from_5531

private theorem nagura_from_3889 : HasNaguraPrime 3889 :=
  lowerNaguraStep (a := 3889) (p := 4639) (by norm_num) (by norm_num) nagura_from_4639

private theorem nagura_from_3271 : HasNaguraPrime 3271 :=
  lowerNaguraStep (a := 3271) (p := 3889) (by norm_num) (by norm_num) nagura_from_3889

private theorem nagura_from_2753 : HasNaguraPrime 2753 :=
  lowerNaguraStep (a := 2753) (p := 3271) (by norm_num) (by norm_num) nagura_from_3271

private theorem nagura_from_2311 : HasNaguraPrime 2311 :=
  lowerNaguraStep (a := 2311) (p := 2753) (by norm_num) (by norm_num) nagura_from_2753

private theorem nagura_from_1951 : HasNaguraPrime 1951 :=
  lowerNaguraStep (a := 1951) (p := 2311) (by norm_num) (by norm_num) nagura_from_2311

private theorem nagura_from_1637 : HasNaguraPrime 1637 :=
  lowerNaguraStep (a := 1637) (p := 1951) (by norm_num) (by norm_num) nagura_from_1951

private theorem nagura_from_1373 : HasNaguraPrime 1373 :=
  lowerNaguraStep (a := 1373) (p := 1637) (by norm_num) (by norm_num) nagura_from_1637

private theorem nagura_from_1153 : HasNaguraPrime 1153 :=
  lowerNaguraStep (a := 1153) (p := 1373) (by norm_num) (by norm_num) nagura_from_1373

private theorem nagura_from_967 : HasNaguraPrime 967 :=
  lowerNaguraStep (a := 967) (p := 1153) (by norm_num) (by norm_num) nagura_from_1153

private theorem nagura_from_811 : HasNaguraPrime 811 :=
  lowerNaguraStep (a := 811) (p := 967) (by norm_num) (by norm_num) nagura_from_967

private theorem nagura_from_683 : HasNaguraPrime 683 :=
  lowerNaguraStep (a := 683) (p := 811) (by norm_num) (by norm_num) nagura_from_811

private theorem nagura_from_577 : HasNaguraPrime 577 :=
  lowerNaguraStep (a := 577) (p := 683) (by norm_num) (by norm_num) nagura_from_683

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

private theorem nagura_from_179 : HasNaguraPrime 179 :=
  lowerNaguraStep (a := 179) (p := 211) (by norm_num) (by norm_num) nagura_from_211

private theorem nagura_from_151 : HasNaguraPrime 151 :=
  lowerNaguraStep (a := 151) (p := 179) (by norm_num) (by norm_num) nagura_from_179

private theorem nagura_from_131 : HasNaguraPrime 131 :=
  lowerNaguraStep (a := 131) (p := 151) (by norm_num) (by norm_num) nagura_from_151

private theorem nagura_from_113 : HasNaguraPrime 113 :=
  lowerNaguraStep (a := 113) (p := 131) (by norm_num) (by norm_num) nagura_from_131

private theorem nagura_from_97 : HasNaguraPrime 97 :=
  lowerNaguraStep (a := 97) (p := 113) (by norm_num) (by norm_num) nagura_from_113

private theorem nagura_from_83 : HasNaguraPrime 83 :=
  lowerNaguraStep (a := 83) (p := 97) (by norm_num) (by norm_num) nagura_from_97

private theorem nagura_from_71 : HasNaguraPrime 71 :=
  lowerNaguraStep (a := 71) (p := 83) (by norm_num) (by norm_num) nagura_from_83

private theorem nagura_from_61 : HasNaguraPrime 61 :=
  lowerNaguraStep (a := 61) (p := 71) (by norm_num) (by norm_num) nagura_from_71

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

theorem witness_floor (ε : ℝ) (he : BertrandNaguraRatioBound ε) : 6 / 31 ≤ ε := by
  by_contra! h
  let z := 1 + ε
  have hz : 0 < z := by dsimp [z]; linarith only [he.1]
  have hz' : 31 * z < 37 := by dsimp [z]; linarith
  let x := (31 + 37 / z) / 2
  have hx1 : 31 < x := by
    have hi := (lt_div_iff₀ hz).mpr hz'
    dsimp [x]
    linarith
  have hx2 : z * x < 37 := by
    have heq : z * x = (31 * z + 37) / 2 := by
      dsimp [x]
      field_simp
    rw [heq]
    linarith only [hz']
  obtain ⟨p, hp, hl, hu⟩ := he.2 x (by linarith only [hx1])
  have hp32 : 32 ≤ p := by
    have hp31 : (31 : ℝ) < p := hx1.trans_le hl
    exact Nat.succ_le_of_lt (by exact_mod_cast hp31)
  have hp37 : p < 37 := by
    have hp37' : (p : ℝ) < 37 := hu.trans_lt hx2
    exact_mod_cast hp37'
  interval_cases p <;> norm_num at hp

set_option pp.fullNames true in
#print axioms witness_floor

theorem target_bound : BertrandNaguraRatioBound (6/31) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  obtain ⟨p, hp, hxp, hpx⟩ := nagura_from_25 x hx
  exact ⟨p, hp, hxp.le, by linarith⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
