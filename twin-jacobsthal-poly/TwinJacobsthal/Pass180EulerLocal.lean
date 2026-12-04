import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace TwinJacobsthal.Pass180

noncomputable def eulerRatio (p : ℕ) : ℝ := (p : ℝ) ^ (-(2 / 3) : ℝ)

noncomputable def eulerExcess (r : ℝ) : ℝ := -Real.log (1 - r) - r

noncomputable def eulerTaylor (n : ℕ) (r : ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, r ^ (i + 2) / (i + 2)) + r ^ (n + 2) / (1 - r)

theorem euler_ratio_pos {p : ℕ} (hp : 0 < p) : 0 < eulerRatio p :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _

theorem euler_ratio_cube (p : ℕ) : eulerRatio p ^ (3 : ℕ) = 1 / (p : ℝ)^2 := by
  rw [eulerRatio, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  norm_num
  rw [Real.rpow_neg (Nat.cast_nonneg p)]
  norm_num [one_div]

theorem euler_ratio_lt_one {p : ℕ} (hp : 1 < p) : eulerRatio p < 1 := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  exact Real.rpow_lt_one_of_one_lt_of_neg hpR (by norm_num)

theorem euler_excess_nonneg {r : ℝ} (hr : r < 1) : 0 ≤ eulerExcess r := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hr)
  unfold eulerExcess
  linarith

theorem euler_excess_le_taylor {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    eulerExcess r ≤ eulerTaylor n r := by
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by rwa [abs_of_nonneg h0]) (n + 1))).1
  rw [abs_of_nonneg h0, Finset.sum_range_succ'] at h
  norm_num [Nat.cast_succ, add_assoc] at h
  unfold eulerExcess eulerTaylor
  linarith only [h]

theorem euler_taylor_mono {r s : ℝ} (h0 : 0 ≤ r) (hrs : r ≤ s) (h1 : s < 1) (n : ℕ) :
    eulerTaylor n r ≤ eulerTaylor n s := by
  unfold eulerTaylor
  apply add_le_add
  · exact Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hrs _) (by positivity)
  · exact div_le_div₀ (pow_nonneg (h0.trans hrs) _) (pow_le_pow_left₀ h0 hrs _) (sub_pos.mpr h1)
      (sub_le_sub_left hrs 1)

theorem euler_excess_tail {p : ℕ} (hp : 10000 ≤ p) :
    eulerExcess (eulerRatio p) ≤ (401 / 798 : ℝ) * (p : ℝ) ^ (-(4 / 3) : ℝ) := by
  have hpR : (10000 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < eulerRatio p := euler_ratio_pos (by omega)
  have hr : eulerRatio p ≤ 1 / 400 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
    rw [euler_ratio_cube]
    have hs : (10000 : ℝ)^2 ≤ (p : ℝ)^2 := pow_le_pow_left₀ (by norm_num) hpR 2
    rw [div_le_iff₀ (by positivity : 0 < (p : ℝ)^2)]
    norm_num
    linarith only [hs]
  let r := eulerRatio p
  have hlt : r < 1 := hr.trans_lt (by norm_num)
  have h := euler_excess_le_taylor hpos.le hlt 1
  have hFrac : r / (1 - r) ≤ (1 / 399 : ℝ) := by
    rw [div_le_iff₀ (sub_pos.mpr hlt)]
    linarith only [hr]
  have ht : eulerTaylor 1 r ≤ (401 / 798 : ℝ) * r^2 := by
    unfold eulerTaylor
    rw [Finset.sum_range_one]
    norm_num
    calc
      _ = r^2 * (1/2 + r / (1-r)) := by ring
      _ ≤ r^2 * (401/798) := mul_le_mul_of_nonneg_left (by linarith only [hFrac]) (sq_nonneg r)
      _ = _ := mul_comm _ _
  have hsq : r^2 = (p : ℝ) ^ (-(4 / 3) : ℝ) := by
    unfold r eulerRatio
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    norm_num
  exact h.trans (hsq ▸ ht)

theorem euler_tail_step {a b : ℝ} (ha : 0 < a) (hab : b = a + 2) :
    b ^ (-(4 / 3) : ℝ) ≤ (3 / 2 : ℝ) * (a ^ (-(1 / 3) : ℝ) - b ^ (-(1 / 3) : ℝ)) := by
  have hab' : a ≤ b := by linarith
  have hz : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab']
    exact fun h => ha.not_le h.1
  have hg := intervalIntegral.intervalIntegrable_rpow (a := a) (b := b)
    (r := (-(4 / 3) : ℝ)) (μ := MeasureTheory.volume) (Or.inr hz)
  have h := intervalIntegral.integral_mono_on hab' intervalIntegrable_const hg
    (fun t ht => Real.rpow_le_rpow_of_nonpos (ha.trans_le ht.1) ht.2 (by norm_num))
  rw [intervalIntegral.integral_const,
    integral_rpow (r := (-(4 / 3) : ℝ)) (Or.inr ⟨by norm_num, hz⟩)] at h
  rw [show b - a = 2 by linarith, smul_eq_mul, show -(4 / 3 : ℝ) + 1 = -(1 / 3 : ℝ) by ring] at h
  linarith only [h]

theorem odd_euler_tail_partial (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 * (j : ℝ) + 10001) ^ (-(4 / 3) : ℝ)) ≤
      (3 / 2 : ℝ) * ((9999 : ℝ) ^ (-(1 / 3) : ℝ) -
        (2 * (m : ℝ) + 9999) ^ (-(1 / 3) : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, show 2 * ((m : ℝ) + 1) + 9999 = 2 * (m : ℝ) + 10001 by ring]
    have h := euler_tail_step (a := 2 * (m : ℝ) + 9999) (b := 2 * (m : ℝ) + 10001)
      (by positivity) (by ring)
    linarith only [ih, h]

theorem odd_euler_tail (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 * (j : ℝ) + 10001) ^ (-(4 / 3) : ℝ)) ≤ 3 / (2 * 21) := by
  have h₀ : (9999 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / 21 := by
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 21^3)
      (by norm_num : (21 : ℝ)^3 ≤ 9999) (by norm_num : -(1 / 3 : ℝ) ≤ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 21),
      show (↑(3 : ℕ) : ℝ) * (-(1 / 3)) = -1 by norm_num, Real.rpow_neg_one] at h
    simpa [one_div] using h
  have h₁ : 0 ≤ (2 * (m : ℝ) + 9999) ^ (-(1 / 3) : ℝ) := by positivity
  exact (odd_euler_tail_partial m).trans (by linarith only [h₀, h₁])

end TwinJacobsthal.Pass180
