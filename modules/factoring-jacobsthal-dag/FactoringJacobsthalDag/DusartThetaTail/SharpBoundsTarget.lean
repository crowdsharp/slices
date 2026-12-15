import FactoringJacobsthalDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The explicit Chebyshev estimate is proved by a signed combination of logarithms of factorials.
The coefficients balance the leading factorial terms. The floor inequalities on the two
finite ranges and all the numerical logarithm estimates are checked by Lean below.
The remaining range uses the sum of positive coefficients as an error bound.
-/

open Finset Nat Real FactoringJacobsthalDag.Specs

set_option maxRecDepth 4096
open scoped ArithmeticFunction

namespace FactoringJacobsthalDag.DusartThetaTail

private theorem log_factorial_eq_psi_weights {m n : ℕ} (hmn : m ≤ n) :
    Real.log (m.factorial : ℝ) =
      ∑ k ∈ range (n + 1), (m / k : ℕ) * ArithmeticFunction.vonMangoldt k := by
  rw [← Real.sum_log_eq_log_factorial]
  calc
    _ = ∑ i ∈ range (m + 1), ∑ k ∈ range (n + 1),
          if i ≠ 0 ∧ k ∣ i then ArithmeticFunction.vonMangoldt k else 0 := by
      rw [show range (m + 1) = insert 0 (Ioc 0 m) by ext i; simp,
        sum_insert (by simp)]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, sum_const_zero, zero_add]
      refine sum_congr rfl fun i hi => ?_
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext k
      simp only [Nat.mem_divisors, mem_filter, mem_range]
      constructor
      · rintro ⟨hki, hi0⟩
        have hi' := (mem_Ioc.mp hi).2
        have hk' := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hki
        exact ⟨by omega, hi0, hki⟩
      · rintro ⟨_, hi0, hki⟩
        exact ⟨hki, hi0⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples', nsmul_eq_mul]

private theorem psi_le_three (x : ℝ) (hx : 0 ≤ x) : Chebyshev.psi x ≤ 3 * x := by
  by_cases h : x < 1
  · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]
    positivity
  have hx1 : 1 ≤ x := le_of_not_gt h
  have hg := Chebyshev.psi_le hx1
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos_of_pos (by linarith)
  have ht := Real.log_le_sub_one_of_pos (div_pos hs (Real.exp_pos 1))
  rw [Real.log_div hs.ne' (Real.exp_ne_zero _), Real.log_exp] at ht
  have he : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 := (le_div_iff₀ (Real.exp_pos 1)).mp (show Real.log (Real.sqrt x) ≤
      Real.sqrt x / Real.exp 1 by linarith)
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc
      _ = Real.log ((Real.sqrt x) ^ (2 : ℕ)) := by rw [Real.sq_sqrt hx]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog : 4 * Real.log (Real.sqrt x) ≤ (3 / 2) * Real.sqrt x := by
    nlinarith [mul_le_mul_of_nonneg_right he (Real.log_nonneg (by
      exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hx).2 (by norm_num; exact hx1)))]
  rw [hlogx] at hg
  have hbound := mul_le_mul_of_nonneg_right hlog hs.le
  nlinarith only [hg, hbound, mul_le_mul_of_nonneg_right hlog4 hx, Real.sq_sqrt hx]

private abbrev FloorWeights := List (ℕ × ℤ)

private def floorValue (ws : FloorWeights) (q : ℕ) : ℤ :=
  (ws.map (fun w => w.2 * ((q / w.1 : ℕ) : ℤ))).sum

private noncomputable def weightSum (ws : FloorWeights) (f : ℕ → ℝ) : ℝ :=
  (ws.map (fun w => (w.2 : ℝ) * f w.1)).sum

private def positiveMass (ws : FloorWeights) : ℕ := (ws.map (fun w => w.2.toNat)).sum

private def absoluteMass (ws : FloorWeights) : ℕ := (ws.map (fun w => w.2.natAbs)).sum

private theorem floorValue_cast (ws : FloorWeights) (q : ℕ) :
    (floorValue ws q : ℝ) = weightSum ws (fun d => (q / d : ℕ)) := by
  induction ws with
  | nil => simp [floorValue, weightSum]
  | cons w ws ih =>
    simp only [floorValue, weightSum, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast] at ih ⊢
    rw [ih]

private theorem weightSum_add (ws : FloorWeights) (f g : ℕ → ℝ) :
    weightSum ws (fun d => f d + g d) = weightSum ws f + weightSum ws g := by
  induction ws with
  | nil => simp [weightSum]
  | cons w ws ih =>
    simp only [weightSum, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih]
    ring

private theorem weightSum_sub (ws : FloorWeights) (f g : ℕ → ℝ) :
    weightSum ws (fun d => f d - g d) = weightSum ws f - weightSum ws g := by
  induction ws with
  | nil => simp [weightSum]
  | cons w ws ih =>
    simp only [weightSum, List.map_cons, List.sum_cons, mul_sub] at ih ⊢
    rw [ih]
    ring

private theorem weightSum_mul (ws : FloorWeights) (f : ℕ → ℝ) (a : ℝ) :
    weightSum ws (fun d => a * f d) = a * weightSum ws f := by
  induction ws with
  | nil => simp [weightSum]
  | cons w ws ih => simp [weightSum] at ih ⊢; rw [ih]; ring

private theorem weightSum_congr (ws : FloorWeights) {f g : ℕ → ℝ}
    (h : ∀ w ∈ ws, f w.1 = g w.1) : weightSum ws f = weightSum ws g := by
  induction ws with
  | nil => simp [weightSum]
  | cons w ws ih =>
    have hi := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [weightSum, List.map_cons, List.sum_cons] at hi ⊢
    rw [h w List.mem_cons_self, hi]

private theorem weightSum_abs_le (ws : FloorWeights) (f : ℕ → ℝ) {b : ℝ}
    (h : ∀ w ∈ ws, |f w.1| ≤ b) :
    |weightSum ws f| ≤ (absoluteMass ws : ℝ) * b := by
  induction ws with
  | nil => simp [weightSum, absoluteMass]
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have ih := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [weightSum, absoluteMass, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)) ih

private theorem fractional_weight_le (ws : FloorWeights) (f : ℕ → ℝ)
    (h : ∀ w ∈ ws, 0 ≤ f w.1 ∧ f w.1 ≤ 1) :
    weightSum ws f ≤ positiveMass ws := by
  induction ws with
  | nil => simp [weightSum, positiveMass]
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have ih := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [weightSum, positiveMass, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    refine add_le_add ?_ ih
    by_cases hw' : 0 ≤ w.2
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hw']
      exact mul_le_of_le_one_right (by exact_mod_cast hw') hw.2
    · exact (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge hw')) hw.1).trans
        (Nat.cast_nonneg _)

private theorem balanced_floor_lower (ws : FloorWeights) (q : ℕ) (hpos : ∀ w ∈ ws, 0 < w.1)
    (hbalance : weightSum ws (fun d => 1 / (d : ℝ)) = 0) :
    -(positiveMass ws : ℝ) ≤ (floorValue ws q : ℝ) := by
  have hgap (w : ℕ × ℤ) (hw : w ∈ ws) :
      0 ≤ (q : ℝ) / w.1 - (q / w.1 : ℕ) ∧
        (q : ℝ) / w.1 - (q / w.1 : ℕ) ≤ 1 := by
    have hd : 0 < (w.1 : ℝ) := by exact_mod_cast hpos w hw
    have h₁ : (q / w.1 : ℕ) * w.1 ≤ q := Nat.div_mul_le_self ..
    have h₂ : q < (q / w.1 + 1) * w.1 :=
      (Nat.div_lt_iff_lt_mul (hpos w hw)).mp (Nat.lt_succ_self _)
    constructor
    · apply sub_nonneg.mpr ((le_div_iff₀ hd).2 _)
      exact_mod_cast h₁
    · apply sub_le_iff_le_add.mpr ((div_le_iff₀ hd).2 _)
      rw [add_comm]
      exact_mod_cast h₂.le
  have hb := fractional_weight_le ws (fun d => (q : ℝ) / d - (q / d : ℕ)) hgap
  rw [weightSum_sub, ← floorValue_cast] at hb
  have hq : weightSum ws (fun d => (q : ℝ) / d) = 0 := by
    simp only [div_eq_mul_inv, one_mul] at hbalance ⊢
    rw [weightSum_mul, hbalance, mul_zero]
  rw [hq] at hb
  linarith

private theorem weighted_log_factorials_eq (ws : FloorWeights) (n : ℕ) :
    weightSum ws (fun d => Real.log ((n / d).factorial : ℝ)) =
      ∑ k ∈ range (n + 1), (floorValue ws (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by
  induction ws with
  | nil => simp [weightSum, floorValue]
  | cons w ws ih =>
    simp only [weightSum, floorValue, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast] at ih ⊢
    rw [ih, log_factorial_eq_psi_weights (Nat.div_le_self n w.1), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [add_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm w.1 k]
    ring

private theorem factorial_evaluation (ws : FloorWeights) (n : ℕ)
    (hpos : ∀ w ∈ ws, 0 < w.1) (hn : ∀ w ∈ ws, w.1 ≤ n)
    (hbalance : weightSum ws (fun d => 1 / (d : ℝ)) = 0) :
    weightSum ws (fun d => Real.log ((n / d).factorial : ℝ)) ≤
      (n : ℝ) * weightSum ws (fun d => -Real.log d / d) +
      (absoluteMass ws : ℝ) * (Real.log n + 1) := by
  by_cases h0 : n = 0
  · have hh : ws = [] := by
      cases ws with
      | nil => rfl
      | cons w ws =>
        have h₁ := hpos w List.mem_cons_self
        have h₂ := hn w List.mem_cons_self
        omega
    simp [hh, weightSum, absoluteMass]
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
  let f : ℕ → ℝ := fun d => (n : ℝ) / d * Real.log ((n : ℝ) / d) - (n : ℝ) / d
  have herror : ∀ w ∈ ws, |Real.log ((n / w.1).factorial : ℝ) - f w.1| ≤ Real.log n + 1 := by
    intro w hw
    have hd : 0 < (w.1 : ℝ) := by exact_mod_cast hpos w hw
    have hq : 1 ≤ (n : ℝ) / w.1 := (le_div_iff₀ hd).2 (by simpa using (show (w.1 : ℝ) ≤ n by exact_mod_cast hn w hw))
    have hf : ⌊(n : ℝ) / (w.1 : ℝ)⌋₊ = n / w.1 := Nat.floor_div_eq_div n w.1
    have hu := Real.sum_log_le hq
    have hl := Real.le_sum_log hq
    rw [hf, Real.sum_log_eq_log_factorial] at hu hl
    have hlog : Real.log ((n : ℝ) / w.1) ≤ Real.log n := by
      apply Real.log_le_log (by linarith)
      exact div_le_self hnreal.le (by exact_mod_cast (hpos w hw))
    dsimp [f]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmain : weightSum ws f = (n : ℝ) * weightSum ws (fun d => -Real.log d / d) := by
    have hf : weightSum ws f = weightSum ws (fun d => ((n : ℝ) * (Real.log n - 1)) * (1 / (d : ℝ)) +
        (n : ℝ) * (-Real.log d / d)) := by
      apply weightSum_congr
      intro w hw
      have hd : (w.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hpos w hw))
      dsimp [f]
      rw [Real.log_div hnreal.ne' hd]
      ring
    rw [hf, weightSum_add, weightSum_mul, hbalance, mul_zero, zero_add, weightSum_mul]
  have he := weightSum_abs_le ws (fun d => Real.log ((n / d).factorial : ℝ) - f d) herror
  rw [weightSum_sub, hmain] at he
  linarith [le_abs_self (weightSum ws (fun d => Real.log ((n / d).factorial : ℝ)) -
    (n : ℝ) * weightSum ws (fun d => -Real.log d / d))]

private theorem psi_sum_range (n : ℕ) : Chebyshev.psi (n : ℝ) =
    ∑ k ∈ range (n + 1), ArithmeticFunction.vonMangoldt k := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  congr 1
  ext k
  simp

private theorem psi_cut_sum {n m : ℕ} (hm : m ≤ n) : Chebyshev.psi (m : ℝ) =
    ∑ k ∈ range (n + 1), (if k ≤ m then ArithmeticFunction.vonMangoldt k else 0) := by
  rw [psi_sum_range, ← sum_filter]
  congr 1
  ext k
  simp only [mem_range, mem_filter]
  omega

private theorem certificate_comparison (ws : FloorWeights) {K T n : ℕ} {D M B : ℝ}
    (hK : 0 < K) (hKT : K ≤ T)
    (hsmall : ∀ q : ℕ, 1 ≤ q → q < K → D ≤ (floorValue ws q : ℝ))
    (hmiddle : ∀ q : ℕ, K ≤ q → q < T → -M ≤ (floorValue ws q : ℝ))
    (hlarge : ∀ q : ℕ, -B ≤ (floorValue ws q : ℝ)) :
    D * Chebyshev.psi (n : ℝ) ≤
      weightSum ws (fun d => Real.log ((n / d).factorial : ℝ)) +
      (D + M) * Chebyshev.psi ((n / K : ℕ) : ℝ) +
      (B - M) * Chebyshev.psi ((n / T : ℕ) : ℝ) := by
  rw [weighted_log_factorials_eq, psi_sum_range n, psi_cut_sum (Nat.div_le_self n K),
    psi_cut_sum (Nat.div_le_self n T), mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  by_cases h0 : k = 0
  · simp [h0]
  have hp : 0 < k := Nat.pos_of_ne_zero h0
  have hT : 0 < T := hK.trans_le hKT
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h₁ : 1 ≤ n / k := (Nat.le_div_iff_mul_le hp).2 (by simpa using hk')
  have hx (a : ℕ) (ha : 0 < a) : k ≤ n / a ↔ a ≤ n / k := by
    rw [Nat.le_div_iff_mul_le ha, Nat.le_div_iff_mul_le hp, Nat.mul_comm]
  have hnon : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hc : k ≤ n / T
  · have hkc : k ≤ n / K := (hx K hK).2 (hKT.trans ((hx T hT).1 hc))
    simp only [hc, hkc, ite_true]
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hlarge (n / k)]) hnon
  · rw [ite_eq_right hc]
    by_cases hkc : k ≤ n / K
    · rw [ite_eq_left hkc, mul_zero, add_zero, ← add_mul]
      have hm := hmiddle (n / k) ((hx K hK).1 hkc) (lt_of_not_ge (mt (hx T hT).2 hc))
      exact mul_le_mul_of_nonneg_right (by linarith) hnon
    · rw [ite_eq_right hkc, mul_zero, mul_zero, add_zero, add_zero]
      apply mul_le_mul_of_nonneg_right (hsmall (n / k) h₁ (lt_of_not_ge (mt (hx K hK).2 hkc))) hnon

private theorem bound_log_of_large {n : ℕ} (hn : 3594642 ≤ n) :
    Real.log (n : ℝ) + 1 ≤ (17 / 3594642 : ℝ) * n := by
  have hlog : Real.log (3594642 : ℝ) ≤ 16 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    rw [show (16 : ℝ) = (16 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have he : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (by norm_num : (3594642 : ℝ) ≤ (8 / 3) ^ (16 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) he 16)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : (3594642 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 3594642 by positivity)
  rw [Real.log_div hn0.ne' (by norm_num)] at h
  linarith

private theorem psi_div_le (n d : ℕ) (hd : 0 < d) :
    Chebyshev.psi ((n / d : ℕ) : ℝ) ≤ (3 / (d : ℝ)) * n := by
  refine (psi_le_three _ (by positivity)).trans ?_
  have hnd : (n / d : ℕ) * d ≤ n := Nat.div_mul_le_self ..
  have h := (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).2
    (show ((n / d : ℕ) : ℝ) * d ≤ n by exact_mod_cast hnd)
  calc
    _ ≤ 3 * ((n : ℝ) / d) := by gcongr
    _ = _ := by ring

private theorem psi_le_of_certificate (ws : FloorWeights) {K T n A : ℕ} {D M B S : ℝ}
    (hn : 3594642 ≤ n) (hK : 0 < K) (hKT : K ≤ T) (hD : 0 < D)
    (hM : 0 ≤ M) (hMB : M ≤ B)
    (hw : ∀ w ∈ ws, 0 < w.1 ∧ w.1 ≤ 3594642)
    (hbalance : weightSum ws (fun d => 1 / (d : ℝ)) = 0)
    (hsmall : ∀ q : ℕ, 1 ≤ q → q < K → D ≤ (floorValue ws q : ℝ))
    (hmiddle : ∀ q : ℕ, K ≤ q → q < T → -M ≤ (floorValue ws q : ℝ))
    (hmass : (positiveMass ws : ℝ) ≤ B) (ha : absoluteMass ws ≤ A)
    (hslope : weightSum ws (fun d => -Real.log d / d) ≤ S)
    (hfinal : S + A * (17 / 3594642 : ℝ) + 3 / (K : ℝ) * (D + M) +
      3 / (T : ℝ) * (B - M) ≤ 41 / 40 * D) :
    Chebyshev.psi (n : ℝ) ≤ (41 / 40 : ℝ) * n := by
  have hpos (w : ℕ × ℤ) (hm : w ∈ ws) := (hw w hm).1
  have hlarge (q : ℕ) : -B ≤ (floorValue ws q : ℝ) :=
    (neg_le_neg hmass).trans (balanced_floor_lower ws q hpos hbalance)
  have hJ := factorial_evaluation ws n hpos (fun w hm => (hw w hm).2.trans hn) hbalance
  have hcoeff := certificate_comparison ws hK hKT hsmall hmiddle hlarge (n := n)
  have hT := hK.trans_le hKT
  have haR : (absoluteMass ws : ℝ) ≤ (A : ℝ) := by exact_mod_cast ha
  have hnn : 0 ≤ (n : ℝ) := by positivity
  have hmassLog : (absoluteMass ws : ℝ) * (Real.log n + 1) ≤
      (A : ℝ) * ((17 / 3594642 : ℝ) * n) := calc
    _ ≤ (absoluteMass ws : ℝ) * ((17 / 3594642 : ℝ) * n) :=
      mul_le_mul_of_nonneg_left (bound_log_of_large hn) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right haR (by positivity)
  have hKbound := mul_le_mul_of_nonneg_left (psi_div_le n K hK) (show 0 ≤ D + M by linarith)
  have hTbound := mul_le_mul_of_nonneg_left (psi_div_le n T hT) (sub_nonneg.mpr hMB)
  have hslope' := mul_le_mul_of_nonneg_left hslope hnn
  have hnumeric := mul_le_mul_of_nonneg_right hfinal hnn
  apply le_of_mul_le_mul_left _ hD
  linarith only [hJ, hcoeff, hmassLog, hKbound, hTbound, hslope', hnumeric]

private def splitWeights (lo hi : ℕ) : FloorWeights → ℤ × FloorWeights
  | [] => (0, [])
  | (d, c) :: ws =>
    let r := splitWeights lo hi ws
    let a := lo / d
    if a = hi / d then (c * (a : ℤ) + r.1, r.2) else (r.1, (d, c) :: r.2)

private theorem splitWeights_spec (ws : FloorWeights) {lo hi q : ℕ} (hl : lo ≤ q) (hh : q ≤ hi) :
    floorValue ws q = (splitWeights lo hi ws).1 + floorValue (splitWeights lo hi ws).2 q := by
  induction ws with
  | nil => simp [floorValue, splitWeights]
  | cons w ws ih =>
    obtain ⟨d, c⟩ := w
    by_cases e : lo / d = hi / d
    · have he : q / d = lo / d := le_antisymm
        (e ▸ Nat.div_le_div_right hh) (Nat.div_le_div_right hl)
      simp only [splitWeights, e, ite_true, floorValue, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, he, e]
      ring
    · simp only [splitWeights, e, ite_false, floorValue, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- Constant floor terms are removed before recursively checking both halves. -/
private def checkFloors (ws : FloorWeights) (low : ℤ) (lo hi : ℕ) : ℕ → Bool
  | 0 => (lo == hi) && decide (low ≤ floorValue ws lo)
  | depth + 1 =>
    let r := splitWeights lo hi ws
    if r.2.isEmpty then decide (low ≤ r.1) else
      let mid := (lo + hi) / 2
      checkFloors r.2 (low - r.1) lo mid depth &&
        checkFloors r.2 (low - r.1) (mid + 1) hi depth

private theorem checkFloors_sound (ws : FloorWeights) (low : ℤ) (lo hi depth : ℕ)
    (h : checkFloors ws low lo hi depth = true) (q : ℕ) (hq : lo ≤ q ∧ q ≤ hi) :
    low ≤ floorValue ws q := by
  induction depth generalizing lo hi ws low with
  | zero =>
    simp only [checkFloors, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have e : q = lo := by omega
    simpa [e] using h.2
  | succ dep ih =>
    rw [checkFloors] at h
    let r := splitWeights lo hi ws
    have hf := splitWeights_spec ws hq.1 hq.2
    change floorValue ws q = r.1 + floorValue r.2 q at hf
    split at h
    · have he : r.2 = [] := List.isEmpty_iff.mp ‹(splitWeights lo hi ws).2.isEmpty = true›
      rw [he] at hf
      rw [hf]
      simpa only [floorValue, List.map_nil, List.sum_nil, add_zero] using
        (of_decide_eq_true h : low ≤ r.1)
    · simp only [Bool.and_eq_true] at h
      by_cases hm : q ≤ (lo + hi) / 2
      · have hb := ih r.2 (low - r.1) lo ((lo + hi) / 2) h.1 ⟨hq.1, hm⟩
        omega
      · have hb := ih r.2 (low - r.1) ((lo + hi) / 2 + 1) hi h.2 ⟨by omega, hq.2⟩
        omega

private theorem log_approx_of_series {d a : ℝ} {k : ℕ} (hd : 0 < d) (hk : k ≤ 10)
    (hu : |1 - (2 : ℝ) ^ k / d| ≤ 1 / 3)
    (hs : |(k : ℝ) * 0.69314718055 +
      (∑ i ∈ range 10, (1 - (2 : ℝ) ^ k / d) ^ (i + 1) / (i + 1)) - a| ≤ 1 / 100000) :
    |Real.log d - a| ≤ 1 / 10000 := by
  let u := 1 - (2 : ℝ) ^ k / d
  let p := ∑ i ∈ range 10, u ^ (i + 1) / (i + 1)
  have hu' : |u| ≤ 1 / 3 := hu
  have hpow : |p + Real.log (1 - u)| ≤ 1 / 30000 := calc
    _ ≤ |u| ^ (10 + 1) / (1 - |u|) := Real.abs_log_sub_add_sum_range_le (by linarith) 10
    _ ≤ ((1 / 3 : ℝ) ^ (11 : ℕ)) / (2 / 3) := by
      calc
        _ ≤ |u| ^ (11 : ℕ) / (2 / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu' 11) (by norm_num)
    _ ≤ _ := by norm_num
  have ht0 : |Real.log 2 - 0.69314718055| ≤ 1 / 1000000000 := by
    exact abs_le.mpr ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  have ht : |(k : ℝ) * (Real.log 2 - 0.69314718055)| ≤ 1 / 100000000 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact (mul_le_mul_of_nonneg_left ht0 (Nat.cast_nonneg k)).trans (by
      have h := (show (k : ℝ) ≤ 10 by exact_mod_cast hk)
      linarith)
  have hwrite : Real.log (1 - u) = (k : ℝ) * Real.log 2 - Real.log d := by
    rw [show 1 - u = (2 : ℝ) ^ k / d by dsimp [u]; ring,
      Real.log_div (by positivity) hd.ne', Real.log_pow]
  have hsplit : Real.log d - a = (k : ℝ) * (Real.log 2 - 0.69314718055) +
      ((k : ℝ) * 0.69314718055 + p - a) - (p + Real.log (1 - u)) := by rw [hwrite]; ring
  rw [hsplit, sub_eq_add_neg]
  have hs' : |(k : ℝ) * 0.69314718055 + p - a| ≤ 1 / 100000 := hs
  have hpow' : |-(p + Real.log (1 - u))| ≤ 1 / 30000 := by simpa only [abs_neg] using hpow
  exact (abs_add_le _ _).trans ((_root_.add_le_add ((abs_add_le _ _).trans (_root_.add_le_add ht hs'))
    hpow').trans (by norm_num))

/-- The prime-factor comparison holds independently of a Chebyshev bound. -/
theorem prime_factor_log_bound (m : ℕ) (hm : 2 ≤ m) :
    (m.primeFactors.card : ℝ) * Real.log ((m.primeFactors.card : ℝ) + 2) ≤
      4 * Real.log (m : ℝ) := by
  classical
  let P := m.primeFactors
  let k := P.card
  let h := k / 2 + 1
  let L := P.filter (fun p => h < p)
  have hL : k ≤ 2 * L.card := by
    have hsmall : (P.filter (fun p => ¬ h < p)).card ≤ h - 1 := by
      have hsub : P.filter (fun p => ¬ h < p) ⊆ Finset.Icc 2 h := by
        intro p hp
        obtain ⟨hpP, hph⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpP).two_le, le_of_not_gt hph⟩
      have hb := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hb
      omega
    have hpartition := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => h < p)
    change L.card + (P.filter (fun p => ¬ h < p)).card = k at hpartition
    have hsmall' : (P.filter (fun p => ¬ h < p)).card ≤ k / 2 := by
      simpa only [show h - 1 = k / 2 by simp [h]] using hsmall
    omega
  have hh : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast (show 1 ≤ h by simp [h])
  have hkR : (k : ℝ) ≤ 2 * (L.card : ℝ) := by exact_mod_cast hL
  have hpow : (k : ℝ) + 2 ≤ ((h : ℝ) + 1) ^ (2 : ℕ) := by
    have hle : (k : ℝ) + 2 ≤ 2 * (h : ℝ) + 1 := by
      exact_mod_cast (show k + 2 ≤ 2 * h + 1 by dsimp [h]; omega)
    nlinarith only [hle, sq_nonneg (h : ℝ)]
  have hlog_le : Real.log ((k : ℝ) + 2) ≤ 2 * Real.log ((h : ℝ) + 1) := by
    have hle := Real.log_le_log (show 0 < (k : ℝ) + 2 by positivity) hpow
    simpa only [Real.log_pow, Nat.cast_ofNat] using hle
  have hlog_nonneg : 0 ≤ Real.log ((h : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hp_pos (p : ℕ) (hp : p ∈ P) : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hp_nonneg (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log (p : ℝ) := by
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hsum : (L.card : ℝ) * Real.log ((h : ℝ) + 1) ≤ Real.log (m : ℝ) := calc
    _ = ∑ _p ∈ L, Real.log ((h : ℝ) + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ L, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp => by
      apply Real.log_le_log (by linarith)
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ P, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => hp_nonneg p hp)
    _ = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun p hp => (hp_pos p hp).ne')]
    _ ≤ _ := by
      apply Real.log_le_log
      · rw [Nat.cast_prod]
        exact Finset.prod_pos hp_pos
      · exact_mod_cast Nat.le_of_dvd (show 0 < m by omega) (Nat.prod_primeFactors_dvd m)
  change (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ _
  calc
    _ ≤ (k : ℝ) * (2 * Real.log ((h : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg k)
    _ ≤ (2 * (L.card : ℝ)) * (2 * Real.log ((h : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hkR (by positivity)
    _ ≤ _ := by nlinarith only [hsum]

theorem theta_eq_locked (n : ℕ) : Chebyshev.theta (n : ℝ) = chebyshevThetaNat n := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  unfold chebyshevThetaNat
  congr 1

private def weights00 : FloorWeights :=
  [(1, 8590278186), (2, -8590278190), (3, -8590278189), (5, -8590278190),
    (6, 8590278192), (7, -8590278186), (10, 8590278190), (11, -8590278191),
    (13, -8590278190), (14, 8590278186), (15, 8590278195), (17, -8590278194)]

private def weights01 : FloorWeights :=
  [(19, -8590278195), (21, 8590278186), (22, 8590278180), (23, -8590278188),
    (26, 8590278190), (29, -8518715751), (30, -8661840630), (31, -6284909031),
    (33, 6284909004), (34, 8590278194), (35, 8590278200), (37, -8590278197)]

private def weights02 : FloorWeights :=
  [(38, 8590278176), (39, 8590278177), (41, -8005341963), (42, -9175214412),
    (43, -5605825892), (44, -2984452284), (46, 8590278188), (47, -8590278172),
    (49, 270329521), (50, -270329500), (51, 8590278177), (53, -6983924321)]

private def weights03 : FloorWeights :=
  [(55, 6983924310), (57, 8590278195), (58, 8518715722), (59, -7804463832),
    (60, -714251940), (61, -8078289719), (62, 5772920564), (65, 8590278190),
    (66, -6284909004), (67, -2514897997), (68, -2014018084), (69, 4528916085)]

private def weights04 : FloorWeights :=
  [(70, -8590278200), (71, -3835014945), (72, -4172404824), (73, 388038581),
    (74, 6323518152), (75, -1308846975), (76, -4270537812), (77, 6875247764),
    (78, -8590278216), (79, -606938830), (81, -1201746699), (82, 1223749304)]

private def weights05 : FloorWeights :=
  [(83, -2160733273), (85, 7387109705), (86, 2173593670), (87, 7309507797),
    (88, 2984452328), (89, -2030423216), (91, 2101985704), (93, 6284909031),
    (94, 8590278172), (95, 8590278195), (97, -3623355072), (98, -1853215966)]

private def weights06 : FloorWeights :=
  [(99, -1078667469), (100, 270329500), (101, -6224180550), (102, -10956375798),
    (103, -5298209481), (104, -801906768), (105, -7976169180), (106, 3879653318),
    (107, -754234012), (109, 14887329), (110, -6640791960), (111, 5247752772)]

private def weights07 : FloorWeights :=
  [(112, -1882983424), (114, -8883234312), (115, 3848922120), (116, -1901862340),
    (117, -535273596), (118, 2443319918), (119, 1273758983), (120, 785814360),
    (121, 82238618), (122, 7996051044), (123, 8005341963), (124, 511988436)]

private def weights08 : FloorWeights :=
  [(126, 584936226), (127, -4976158704), (128, -1733481984), (129, 3725188341),
    (130, -8590278190), (131, -821739158), (132, 1372808844), (133, 3429329988),
    (134, 1518950702), (136, 2014018152), (137, -1523983205), (138, -5326065012)]

private def weights09 : FloorWeights :=
  [(140, 2990345680), (141, 8131856904), (142, 1765384328), (143, 126429446),
    (144, 1960876656), (145, 3872374785), (146, -388038508), (147, 510872481),
    (148, 1485558140), (149, -6939539261), (151, -2981488809), (152, -379951360)]

private def weights10 : FloorWeights :=
  [(153, -958300353), (154, -3847001004), (155, 3256662220), (156, 694335096),
    (158, 606938830), (159, 3870540975), (160, 519829440), (161, 1899218629),
    (162, 1201746780), (163, -3665352964), (164, 1856667288), (165, -4678555200)]

private def weights11 : FloorWeights :=
  [(166, 2160733190), (167, -4065510124), (170, -5603931680), (171, -2290777560),
    (174, -6545593422), (177, 3639298062), (178, 1020761648), (182, -519099126),
    (184, -387103800), (185, 1209308555), (186, -3493272696), (190, -8590278100)]

private def weights12 : FloorWeights :=
  [(191, -694366175), (193, 175633860), (194, 4277673422), (195, -3551122185),
    (197, 781201924), (198, 1248487416), (199, 34051089), (200, 392057200),
    (201, 609173112), (202, 5703492826), (203, 6105445864), (204, -394890552)]

private def weights13 : FloorWeights :=
  [(205, 194622490), (206, 2020679338), (207, -5173612686), (210, 9294438720),
    (212, 1748627940), (213, 960682398), (215, 1337986495), (216, 4172404824),
    (217, 6284908938), (218, 535997908), (219, 1652968638), (220, 6406949780)]

private def weights14 : FloorWeights :=
  [(221, 2232755928), (222, -2980992690), (223, -6463497562), (225, 1065049875),
    (227, -1186727171), (230, -3390500840), (231, -3154957113), (238, -2017816598),
    (240, 1413500400), (244, -1082872732), (245, -4030376665), (246, -3729783612)]

private def weights15 : FloorWeights :=
  [(247, -449003763), (252, 861893676), (254, 1386851938), (255, -1191948030),
    (256, -1036033280), (257, -363345315), (261, -1324310085), (263, 1336585462),
    (265, 3927056200), (268, 1919960576), (269, 520687698), (272, 672927184)]

private def weights16 : FloorWeights :=
  [(276, 53546484), (277, 2133216888), (282, -8076186720), (284, 4009468548),
    (285, -5174929965), (290, -2362569680), (295, 1909316700), (297, -117163233),
    (298, 1161199316), (299, -1425785686), (301, -2028486558), (303, 95316831)]

private def weights17 : FloorWeights :=
  [(305, 4201407635), (306, 3152427300), (307, 1985003363), (309, 4212978306),
    (310, -1539634530), (317, 515773582), (321, -1217704833), (322, -692767222),
    (324, -1048762404), (328, 649366856), (329, 1879558576), (331, -448090588)]

private def weights18 : FloorWeights :=
  [(333, 102744819), (334, -1764163284), (336, 438578448), (337, -1793450981),
    (338, -1405766336), (341, 1643511903), (342, 2064910500), (343, 450969883),
    (344, 2710932592), (345, 212439960), (347, -6790381581), (350, 1470961800)]

private def weights19 : FloorWeights :=
  [(351, 381552093), (355, 203102600), (356, -695426420), (357, -1942559094),
    (358, -1168371306), (361, 2125679549), (362, 26620394), (364, -1480812788),
    (368, -547176256), (370, -343308570), (376, -375014880), (378, 955534104)]

private def weights20 : FloorWeights :=
  [(381, 1454160795), (382, 694366366), (385, -4763915695), (390, 6108759540),
    (391, 261353002), (398, -847723682), (405, -2738042190), (406, -1941611770),
    (410, 156667150), (416, 62986560), (421, 467786993), (426, -5743632330)]

private def weights21 : FloorWeights :=
  [(428, -359710888), (429, -263387982), (434, -2055294668), (435, -3412555425),
    (436, -2321904484), (438, -1652968638), (439, -186964832), (442, -2094149148),
    (446, 1783121380), (451, 6056856036), (453, 635510076), (455, -4347911750)]

private def weights22 : FloorWeights :=
  [(461, 17266755), (462, 2069644962), (463, 1085231256), (464, 1901862224),
    (475, -8479702850), (477, -3095705673), (479, -527915959), (489, 5168592102),
    (490, 139735260), (493, 1093671200), (499, 105338900), (500, -911886500)]

private def weights23 : FloorWeights :=
  [(505, -241830360), (507, -279219603), (508, -2194831780), (513, 1729523070),
    (515, 1749311315), (530, -2496729830), (535, 218867430), (540, 785814480),
    (541, -2386077254), (542, -722996564), (547, 1186918343), (548, 292090576)]

private def weights24 : FloorWeights :=
  [(551, 2549574527), (558, -3532636062), (560, -533457680), (563, -4513418427),
    (570, 2686121580), (571, 292334299), (574, -2203319090), (577, -17266725),
    (583, 879692781), (586, -2446415220), (593, -29017862), (597, -1514432586)]

private def weights25 : FloorWeights :=
  [(599, -906507432), (602, -1506311156), (609, -3337567863), (613, -90964909),
    (614, -1985003670), (618, -3149297718), (620, -3722849520)]

private def certificateWeights : FloorWeights :=
  weights00 ++
  weights01 ++
  weights02 ++
  weights03 ++
  weights04 ++
  weights05 ++
  weights06 ++
  weights07 ++
  weights08 ++
  weights09 ++
  weights10 ++
  weights11 ++
  weights12 ++
  weights13 ++
  weights14 ++
  weights15 ++
  weights16 ++
  weights17 ++
  weights18 ++
  weights19 ++
  weights20 ++
  weights21 ++
  weights22 ++
  weights23 ++
  weights24 ++
  weights25

private theorem weights_balanced :
    weightSum certificateWeights (fun d => 1 / (d : ℝ)) = 0 := by
  norm_num [weightSum, weights00, weights01, weights02, weights03, weights04, weights05, weights06, weights07, weights08, weights09, weights10, weights11, weights12, weights13, weights14, weights15, weights16, weights17, weights18, weights19, weights20, weights21, weights22, weights23, weights24, weights25, certificateWeights]

private theorem weights_supported : ∀ w ∈ certificateWeights, 0 < w.1 ∧ w.1 ≤ 3594642 := by
  have h : certificateWeights.all (fun w => decide (0 < w.1 ∧ w.1 ≤ 3594642)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

private theorem weights_mass : positiveMass certificateWeights = 469475895465 := rfl

private theorem weights_abs : absoluteMass certificateWeights = 989563308789 := rfl

private theorem slope00 :
    weightSum weights00 (fun d => -Real.log d / d) ≤ 8564173002 := by
  have h0 : (8590278186 : ℝ) * (-Real.log 1 / 1) ≤ 859028 := by
    have h := abs_le.mp (log_approx_of_series (d := 1) (k := 0) (a := 0 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-8590278190 : ℝ) * (-Real.log 2 / 2) ≤ 2977593152 := by
    have h := abs_le.mp (log_approx_of_series (d := 2) (k := 1) (a := 6931472 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-8590278189 : ℝ) * (-Real.log 3 / 3) ≤ 3146079145 := by
    have h := abs_le.mp (log_approx_of_series (d := 3) (k := 1) (a := 10986115 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-8590278190 : ℝ) * (-Real.log 5 / 5) ≤ 2765275664 := by
    have h := abs_le.mp (log_approx_of_series (d := 5) (k := 2) (a := 16094379 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (8590278192 : ℝ) * (-Real.log 6 / 6) ≤ (-2565141109) := by
    have h := abs_le.mp (log_approx_of_series (d := 6) (k := 2) (a := 17917587 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-8590278186 : ℝ) * (-Real.log 7 / 7) ≤ 2388109731 := by
    have h := abs_le.mp (log_approx_of_series (d := 7) (k := 3) (a := 19459101 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (8590278190 : ℝ) * (-Real.log 10 / 10) ≤ (-1977898753) := by
    have h := abs_le.mp (log_approx_of_series (d := 10) (k := 3) (a := 23025851 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-8590278191 : ℝ) * (-Real.log 11 / 11) ≤ 1872676898 := by
    have h := abs_le.mp (log_approx_of_series (d := 11) (k := 3) (a := 23978952 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (-8590278190 : ℝ) * (-Real.log 13 / 13) ≤ 1694960610 := by
    have h := abs_le.mp (log_approx_of_series (d := 13) (k := 4) (a := 25649494 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (8590278186 : ℝ) * (-Real.log 14 / 14) ≤ (-1619241237) := by
    have h := abs_le.mp (log_approx_of_series (d := 14) (k := 4) (a := 26390573 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (8590278195 : ℝ) * (-Real.log 15 / 15) ≤ (-1550803037) := by
    have h := abs_le.mp (log_approx_of_series (d := 15) (k := 4) (a := 27080502 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-8590278194 : ℝ) * (-Real.log 17 / 17) ≤ 1431702910 := by
    have h := abs_le.mp (log_approx_of_series (d := 17) (k := 4) (a := 28332133 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights00, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope01 :
    weightSum weights01 (fun d => -Real.log d / d) ≤ 50104074 := by
  have h0 : (-8590278195 : ℝ) * (-Real.log 19 / 19) ≤ 1331284693 := by
    have h := abs_le.mp (log_approx_of_series (d := 19) (k := 4) (a := 29444390 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (8590278186 : ℝ) * (-Real.log 21 / 21) ≤ (-1245354063) := by
    have h := abs_le.mp (log_approx_of_series (d := 21) (k := 4) (a := 30445224 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (8590278180 : ℝ) * (-Real.log 22 / 22) ≤ (-1206911593) := by
    have h := abs_le.mp (log_approx_of_series (d := 22) (k := 4) (a := 30910424 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-8590278188 : ℝ) * (-Real.log 23 / 23) ≤ 1171114120 := by
    have h := abs_le.mp (log_approx_of_series (d := 23) (k := 4) (a := 31354940 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (8590278190 : ℝ) * (-Real.log 26 / 26) ≤ (-1076426779) := by
    have h := abs_le.mp (log_approx_of_series (d := 26) (k := 5) (a := 32580965 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-8518715751 : ℝ) * (-Real.log 29 / 29) ≤ 989168540 := by
    have h := abs_le.mp (log_approx_of_series (d := 29) (k := 5) (a := 33672958 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-8661840630 : ℝ) * (-Real.log 30 / 30) ≤ 982049868 := by
    have h := abs_le.mp (log_approx_of_series (d := 30) (k := 5) (a := 34011974 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-6284909031 : ℝ) * (-Real.log 31 / 31) ≤ 696223409 := by
    have h := abs_le.mp (log_approx_of_series (d := 31) (k := 5) (a := 34339872 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (6284909004 : ℝ) * (-Real.log 33 / 33) ≤ (-665897078) := by
    have h := abs_le.mp (log_approx_of_series (d := 33) (k := 5) (a := 34965076 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (8590278194 : ℝ) * (-Real.log 34 / 34) ≤ (-890928196) := by
    have h := abs_le.mp (log_approx_of_series (d := 34) (k := 5) (a := 35263605 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (8590278200 : ℝ) * (-Real.log 35 / 35) ≤ (-872587721) := by
    have h := abs_le.mp (log_approx_of_series (d := 35) (k := 5) (a := 35553481 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-8590278197 : ℝ) * (-Real.log 37 / 37) ≤ 838368874 := by
    have h := abs_le.mp (log_approx_of_series (d := 37) (k := 5) (a := 36109179 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope02 :
    weightSum weights02 (fun d => -Real.log d / d) ≤ 508841370 := by
  have h0 : (8590278176 : ℝ) * (-Real.log 38 / 38) ≤ (-822289955) := by
    have h := abs_le.mp (log_approx_of_series (d := 38) (k := 5) (a := 36375862 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (8590278177 : ℝ) * (-Real.log 39 / 39) ≤ (-806927031) := by
    have h := abs_le.mp (log_approx_of_series (d := 39) (k := 5) (a := 36635616 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-8005341963 : ℝ) * (-Real.log 41 / 41) ≤ 725102808 := by
    have h := abs_le.mp (log_approx_of_series (d := 41) (k := 5) (a := 37135721 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-9175214412 : ℝ) * (-Real.log 42 / 42) ≤ 816543751 := by
    have h := abs_le.mp (log_approx_of_series (d := 42) (k := 5) (a := 37376696 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-5605825892 : ℝ) * (-Real.log 43 / 43) ≤ 490353337 := by
    have h := abs_le.mp (log_approx_of_series (d := 43) (k := 5) (a := 37612001 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-2984452284 : ℝ) * (-Real.log 44 / 44) ≤ 256682540 := by
    have h := abs_le.mp (log_approx_of_series (d := 44) (k := 5) (a := 37841896 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (8590278188 : ℝ) * (-Real.log 46 / 46) ≤ (-714961589) := by
    have h := abs_le.mp (log_approx_of_series (d := 46) (k := 5) (a := 38286411 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-8590278172 : ℝ) * (-Real.log 47 / 47) ≤ 703716904 := by
    have h := abs_le.mp (log_approx_of_series (d := 47) (k := 5) (a := 38501472 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (270329521 : ℝ) * (-Real.log 49 / 49) ≤ (-21470345) := by
    have h := abs_le.mp (log_approx_of_series (d := 49) (k := 6) (a := 38918205 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-270329500 : ℝ) * (-Real.log 50 / 50) ≤ 21151246 := by
    have h := abs_le.mp (log_approx_of_series (d := 50) (k := 6) (a := 39120231 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (8590278177 : ℝ) * (-Real.log 51 / 51) ≤ (-662247401) := by
    have h := abs_le.mp (log_approx_of_series (d := 51) (k := 6) (a := 39318257 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-6983924321 : ℝ) * (-Real.log 53 / 53) ≤ 523187105 := by
    have h := abs_le.mp (log_approx_of_series (d := 53) (k := 6) (a := 39702919 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights02, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope03 :
    weightSum weights03 (fun d => -Real.log d / d) ≤ (-1114019672) := by
  have h0 : (6983924310 : ℝ) * (-Real.log 55 / 55) ≤ (-508840242) := by
    have h := abs_le.mp (log_approx_of_series (d := 55) (k := 6) (a := 40073332 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (8590278195 : ℝ) * (-Real.log 57 / 57) ≤ (-609299585) := by
    have h := abs_le.mp (log_approx_of_series (d := 57) (k := 6) (a := 40430513 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (8518715722 : ℝ) * (-Real.log 58 / 58) ≤ (-596360478) := by
    have h := abs_le.mp (log_approx_of_series (d := 58) (k := 6) (a := 40604430 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-7804463832 : ℝ) * (-Real.log 59 / 59) ≤ 539385994 := by
    have h := abs_le.mp (log_approx_of_series (d := 59) (k := 6) (a := 40775374 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-714251940 : ℝ) * (-Real.log 60 / 60) ≤ 48741084 := by
    have h := abs_le.mp (log_approx_of_series (d := 60) (k := 6) (a := 40943446 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-8078289719 : ℝ) * (-Real.log 61 / 61) ≤ 544420299 := by
    have h := abs_le.mp (log_approx_of_series (d := 61) (k := 6) (a := 41108739 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (5772920564 : ℝ) * (-Real.log 62 / 62) ≤ (-384274867) := by
    have h := abs_le.mp (log_approx_of_series (d := 62) (k := 6) (a := 41271344 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (8590278190 : ℝ) * (-Real.log 65 / 65) ≤ (-551665986) := by
    have h := abs_le.mp (log_approx_of_series (d := 65) (k := 6) (a := 41743873 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (-6284909004 : ℝ) * (-Real.log 66 / 66) ≤ 398973137 := by
    have h := abs_le.mp (log_approx_of_series (d := 66) (k := 6) (a := 41896547 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-2514897997 : ℝ) * (-Real.log 67 / 67) ≤ 157830217 := by
    have h := abs_le.mp (log_approx_of_series (d := 67) (k := 6) (a := 42046926 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-2014018084 : ℝ) * (-Real.log 68 / 68) ≤ 124975974 := by
    have h := abs_le.mp (log_approx_of_series (d := 68) (k := 6) (a := 42195077 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (4528916085 : ℝ) * (-Real.log 69 / 69) ≤ (-277905219) := by
    have h := abs_le.mp (log_approx_of_series (d := 69) (k := 6) (a := 42341065 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights03, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope04 :
    weightSum weights04 (fun d => -Real.log d / d) ≤ 1052564720 := by
  have h0 : (-8590278200 : ℝ) * (-Real.log 70 / 70) ≤ 521380211 := by
    have h := abs_le.mp (log_approx_of_series (d := 70) (k := 6) (a := 42484952 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-3835014945 : ℝ) * (-Real.log 71 / 71) ≤ 230251052 := by
    have h := abs_le.mp (log_approx_of_series (d := 71) (k := 6) (a := 42626799 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-4172404824 : ℝ) * (-Real.log 72 / 72) ≤ 247838883 := by
    have h := abs_le.mp (log_approx_of_series (d := 72) (k := 6) (a := 42766661 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (388038581 : ℝ) * (-Real.log 73 / 73) ≤ (-22805821) := by
    have h := abs_le.mp (log_approx_of_series (d := 73) (k := 6) (a := 42904594 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (6323518152 : ℝ) * (-Real.log 74 / 74) ≤ (-367786505) := by
    have h := abs_le.mp (log_approx_of_series (d := 74) (k := 6) (a := 43040651 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-1308846975 : ℝ) * (-Real.log 75 / 75) ≤ 75347495 := by
    have h := abs_le.mp (log_approx_of_series (d := 75) (k := 6) (a := 43174881 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-4270537812 : ℝ) * (-Real.log 76 / 76) ≤ 243355097 := by
    have h := abs_le.mp (log_approx_of_series (d := 76) (k := 6) (a := 43307333 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (6875247764 : ℝ) * (-Real.log 77 / 77) ≤ (-387844816) := by
    have h := abs_le.mp (log_approx_of_series (d := 77) (k := 6) (a := 43438054 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (-8590278216 : ℝ) * (-Real.log 78 / 78) ≤ 479823074 := by
    have h := abs_le.mp (log_approx_of_series (d := 78) (k := 6) (a := 43567088 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-606938830 : ℝ) * (-Real.log 79 / 79) ≤ 33570232 := by
    have h := abs_le.mp (log_approx_of_series (d := 79) (k := 6) (a := 43694479 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-1201746699 : ℝ) * (-Real.log 81 / 81) ≤ 65199198 := by
    have h := abs_le.mp (log_approx_of_series (d := 81) (k := 6) (a := 43944492 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (1223749304 : ℝ) * (-Real.log 82 / 82) ≤ (-65763380) := by
    have h := abs_le.mp (log_approx_of_series (d := 82) (k := 6) (a := 44067192 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights04, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope05 :
    weightSum weights05 (fun d => -Real.log d / d) ≤ (-1788130897) := by
  have h0 : (-2160733273 : ℝ) * (-Real.log 83 / 83) ≤ 115037976 := by
    have h := abs_le.mp (log_approx_of_series (d := 83) (k := 6) (a := 44188406 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (7387109705 : ℝ) * (-Real.log 85 / 85) ≤ (-386089565) := by
    have h := abs_le.mp (log_approx_of_series (d := 85) (k := 6) (a := 44426512 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (2173593670 : ℝ) * (-Real.log 86 / 86) ≤ (-112578182) := by
    have h := abs_le.mp (log_approx_of_series (d := 86) (k := 6) (a := 44543473 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (7309507797 : ℝ) * (-Real.log 87 / 87) ≤ (-375205277) := by
    have h := abs_le.mp (log_approx_of_series (d := 87) (k := 6) (a := 44659081 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (2984452328 : ℝ) * (-Real.log 88 / 88) ≤ (-151842039) := by
    have h := abs_le.mp (log_approx_of_series (d := 88) (k := 6) (a := 44773367 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-2030423216 : ℝ) * (-Real.log 89 / 89) ≤ 102404881 := by
    have h := abs_le.mp (log_approx_of_series (d := 89) (k := 6) (a := 44886363 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (2101985704 : ℝ) * (-Real.log 91 / 91) ≤ (-104192874) := by
    have h := abs_le.mp (log_approx_of_series (d := 91) (k := 6) (a := 45108593 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (6284909031 : ℝ) * (-Real.log 93 / 93) ≤ (-306304779) := by
    have h := abs_le.mp (log_approx_of_series (d := 93) (k := 6) (a := 45325991 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (8590278172 : ℝ) * (-Real.log 94 / 94) ≤ (-415184072) := by
    have h := abs_le.mp (log_approx_of_series (d := 94) (k := 6) (a := 45432943 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (8590278195 : ℝ) * (-Real.log 95 / 95) ≤ (-411770581) := by
    have h := abs_le.mp (log_approx_of_series (d := 95) (k := 6) (a := 45538763 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-3623355072 : ℝ) * (-Real.log 97 / 97) ≤ 170888303 := by
    have h := abs_le.mp (log_approx_of_series (d := 97) (k := 7) (a := 45747112 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-1853215966 : ℝ) * (-Real.log 98 / 98) ≤ 86705312 := by
    have h := abs_le.mp (log_approx_of_series (d := 98) (k := 7) (a := 45849676 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights05, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope06 :
    weightSum weights06 (fun d => -Real.log d / d) ≤ 1369347953 := by
  have h0 : (-1078667469 : ℝ) * (-Real.log 99 / 99) ≤ 50067821 := by
    have h := abs_le.mp (log_approx_of_series (d := 99) (k := 7) (a := 45951199 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (270329500 : ℝ) * (-Real.log 100 / 100) ≤ (-12448863) := by
    have h := abs_le.mp (log_approx_of_series (d := 100) (k := 7) (a := 46051702 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-6224180550 : ℝ) * (-Real.log 101 / 101) ≤ 284415508 := by
    have h := abs_le.mp (log_approx_of_series (d := 101) (k := 7) (a := 46151206 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-10956375798 : ℝ) * (-Real.log 102 / 102) ≤ 496804272 := by
    have h := abs_le.mp (log_approx_of_series (d := 102) (k := 7) (a := 46249728 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-5298209481 : ℝ) * (-Real.log 103 / 103) ≤ 238410631 := by
    have h := abs_le.mp (log_approx_of_series (d := 103) (k := 7) (a := 46347290 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-801906768 : ℝ) * (-Real.log 104 / 104) ≤ 35812007 := by
    have h := abs_le.mp (log_approx_of_series (d := 104) (k := 7) (a := 46443909 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-7976169180 : ℝ) * (-Real.log 105 / 105) ≤ 353538792 := by
    have h := abs_le.mp (log_approx_of_series (d := 105) (k := 7) (a := 46539604 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (3879653318 : ℝ) * (-Real.log 106 / 106) ≤ (-170680556) := by
    have h := abs_le.mp (log_approx_of_series (d := 106) (k := 7) (a := 46634391 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (-754234012 : ℝ) * (-Real.log 107 / 107) ≤ 32939083 := by
    have h := abs_le.mp (log_approx_of_series (d := 107) (k := 7) (a := 46728288 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (14887329 : ℝ) * (-Real.log 109 / 109) ≤ (-640735) := by
    have h := abs_le.mp (log_approx_of_series (d := 109) (k := 7) (a := 46913479 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-6640791960 : ℝ) * (-Real.log 110 / 110) ≤ 283777969 := by
    have h := abs_le.mp (log_approx_of_series (d := 110) (k := 7) (a := 47004804 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (5247752772 : ℝ) * (-Real.log 111 / 111) ≤ (-222647976) := by
    have h := abs_le.mp (log_approx_of_series (d := 111) (k := 7) (a := 47095302 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights06, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope07 :
    weightSum weights07 (fun d => -Real.log d / d) ≤ (-443172254) := by
  have h0 : (-1882983424 : ℝ) * (-Real.log 112 / 112) ≤ 79330746 := by
    have h := abs_le.mp (log_approx_of_series (d := 112) (k := 7) (a := 47184989 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-8883234312 : ℝ) * (-Real.log 114 / 114) ≤ 369067092 := by
    have h := abs_le.mp (log_approx_of_series (d := 114) (k := 7) (a := 47361984 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (3848922120 : ℝ) * (-Real.log 115 / 115) ≤ (-158804254) := by
    have h := abs_le.mp (log_approx_of_series (d := 115) (k := 7) (a := 47449321 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-1901862340 : ℝ) * (-Real.log 116 / 116) ≤ 77938486 := by
    have h := abs_le.mp (log_approx_of_series (d := 116) (k := 7) (a := 47535902 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-535273596 : ℝ) * (-Real.log 117 / 117) ≤ 21787346 := by
    have h := abs_le.mp (log_approx_of_series (d := 117) (k := 7) (a := 47621739 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (2443319918 : ℝ) * (-Real.log 118 / 118) ≤ (-98780206) := by
    have h := abs_le.mp (log_approx_of_series (d := 118) (k := 7) (a := 47706846 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (1273758983 : ℝ) * (-Real.log 119 / 119) ≤ (-51153984) := by
    have h := abs_le.mp (log_approx_of_series (d := 119) (k := 7) (a := 47791235 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (785814360 : ℝ) * (-Real.log 120 / 120) ≤ (-31350009) := by
    have h := abs_le.mp (log_approx_of_series (d := 120) (k := 7) (a := 47874917 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (82238618 : ℝ) * (-Real.log 121 / 121) ≤ (-3259429) := by
    have h := abs_le.mp (log_approx_of_series (d := 121) (k := 7) (a := 47957905 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (7996051044 : ℝ) * (-Real.log 122 / 122) ≤ (-314855717) := by
    have h := abs_le.mp (log_approx_of_series (d := 122) (k := 7) (a := 48040210 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (8005341963 : ℝ) * (-Real.log 123 / 123) ≤ (-313190090) := by
    have h := abs_le.mp (log_approx_of_series (d := 123) (k := 7) (a := 48121844 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (511988436 : ℝ) * (-Real.log 124 / 124) ≤ (-19902235) := by
    have h := abs_le.mp (log_approx_of_series (d := 124) (k := 7) (a := 48202816 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights07, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope08 :
    weightSum weights08 (fun d => -Real.log d / d) ≤ 384725223 := by
  have h0 : (584936226 : ℝ) * (-Real.log 126 / 126) ≤ (-22451253) := by
    have h := abs_le.mp (log_approx_of_series (d := 126) (k := 7) (a := 48362819 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-4976158704 : ℝ) * (-Real.log 127 / 127) ≤ 189810563 := by
    have h := abs_le.mp (log_approx_of_series (d := 127) (k := 7) (a := 48441871 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-1733481984 : ℝ) * (-Real.log 128 / 128) ≤ 65711567 := by
    have h := abs_le.mp (log_approx_of_series (d := 128) (k := 7) (a := 48520303 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (3725188341 : ℝ) * (-Real.log 129 / 129) ≤ (-140335999) := by
    have h := abs_le.mp (log_approx_of_series (d := 129) (k := 7) (a := 48598124 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-8590278190 : ℝ) * (-Real.log 130 / 130) ≤ 321648727 := by
    have h := abs_le.mp (log_approx_of_series (d := 130) (k := 7) (a := 48675345 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-821739158 : ℝ) * (-Real.log 131 / 131) ≤ 30581853 := by
    have h := abs_le.mp (log_approx_of_series (d := 131) (k := 7) (a := 48751973 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (1372808844 : ℝ) * (-Real.log 132 / 132) ≤ (-50780426) := by
    have h := abs_le.mp (log_approx_of_series (d := 132) (k := 7) (a := 48828019 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (3429329988 : ℝ) * (-Real.log 133 / 133) ≤ (-126092314) := by
    have h := abs_le.mp (log_approx_of_series (d := 133) (k := 7) (a := 48903491 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (1518950702 : ℝ) * (-Real.log 134 / 134) ≤ (-55518099) := by
    have h := abs_le.mp (log_approx_of_series (d := 134) (k := 7) (a := 48978398 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (2014018152 : ℝ) * (-Real.log 136 / 136) ≤ (-72749814) := by
    have h := abs_le.mp (log_approx_of_series (d := 136) (k := 7) (a := 49126549 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-1523983205 : ℝ) * (-Real.log 137 / 137) ≤ 54730808 := by
    have h := abs_le.mp (log_approx_of_series (d := 137) (k := 7) (a := 49199809 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-5326065012 : ℝ) * (-Real.log 138 / 138) ≤ 190169610 := by
    have h := abs_le.mp (log_approx_of_series (d := 138) (k := 7) (a := 49272537 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope09 :
    weightSum weights09 (fun d => -Real.log d / d) ≤ (-367101536) := by
  have h0 : (2990345680 : ℝ) * (-Real.log 140 / 140) ≤ (-105549428) := by
    have h := abs_le.mp (log_approx_of_series (d := 140) (k := 7) (a := 49416424 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (8131856904 : ℝ) * (-Real.log 141 / 141) ≤ (-285402795) := by
    have h := abs_le.mp (log_approx_of_series (d := 141) (k := 7) (a := 49487599 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (1765384328 : ℝ) * (-Real.log 142 / 142) ≤ (-61611006) := by
    have h := abs_le.mp (log_approx_of_series (d := 142) (k := 7) (a := 49558271 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (126429446 : ℝ) * (-Real.log 143 / 143) ≤ (-4387671) := by
    have h := abs_le.mp (log_approx_of_series (d := 143) (k := 7) (a := 49628446 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (1960876656 : ℝ) * (-Real.log 144 / 144) ≤ (-67673574) := by
    have h := abs_le.mp (log_approx_of_series (d := 144) (k := 7) (a := 49698133 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (3872374785 : ℝ) * (-Real.log 145 / 145) ≤ (-132906143) := by
    have h := abs_le.mp (log_approx_of_series (d := 145) (k := 7) (a := 49767337 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-388038508 : ℝ) * (-Real.log 146 / 146) ≤ 13245686 := by
    have h := abs_le.mp (log_approx_of_series (d := 146) (k := 7) (a := 49836066 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (510872481 : ℝ) * (-Real.log 147 / 147) ≤ (-17343017) := by
    have h := abs_le.mp (log_approx_of_series (d := 147) (k := 7) (a := 49904326 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (1485558140 : ℝ) * (-Real.log 148 / 148) ≤ (-50158789) := by
    have h := abs_le.mp (log_approx_of_series (d := 148) (k := 7) (a := 49972123 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-6939539261 : ℝ) * (-Real.log 149 / 149) ≤ 233058898 := by
    have h := abs_le.mp (log_approx_of_series (d := 149) (k := 7) (a := 50039463 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-2981488809 : ℝ) * (-Real.log 151 / 151) ≤ 99067959 := by
    have h := abs_le.mp (log_approx_of_series (d := 151) (k := 7) (a := 50172798 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-379951360 : ℝ) * (-Real.log 152 / 152) ≤ 12558344 := by
    have h := abs_le.mp (log_approx_of_series (d := 152) (k := 7) (a := 50238805 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope10 :
    weightSum weights10 (fun d => -Real.log d / d) ≤ (-26519189) := by
  have h0 : (-958300353 : ℝ) * (-Real.log 153 / 153) ≤ 31508277 := by
    have h := abs_le.mp (log_approx_of_series (d := 153) (k := 7) (a := 50304379 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-3847001004 : ℝ) * (-Real.log 154 / 154) ≤ 125828224 := by
    have h := abs_le.mp (log_approx_of_series (d := 154) (k := 7) (a := 50369526 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (3256662220 : ℝ) * (-Real.log 155 / 155) ≤ (-105963911) := by
    have h := abs_le.mp (log_approx_of_series (d := 155) (k := 7) (a := 50434251 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (694335096 : ℝ) * (-Real.log 156 / 156) ≤ (-22475787) := by
    have h := abs_le.mp (log_approx_of_series (d := 156) (k := 7) (a := 50498560 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (606938830 : ℝ) * (-Real.log 158 / 158) ≤ (-19446992) := by
    have h := abs_le.mp (log_approx_of_series (d := 158) (k := 7) (a := 50625950 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (3870540975 : ℝ) * (-Real.log 159 / 159) ≤ (-123390027) := by
    have h := abs_le.mp (log_approx_of_series (d := 159) (k := 7) (a := 50689042 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (519829440 : ℝ) * (-Real.log 160 / 160) ≤ (-16488579) := by
    have h := abs_le.mp (log_approx_of_series (d := 160) (k := 7) (a := 50751738 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (1899218629 : ℝ) * (-Real.log 161 / 161) ≤ (-59941043) := by
    have h := abs_le.mp (log_approx_of_series (d := 161) (k := 7) (a := 50814044 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (1201746780 : ℝ) * (-Real.log 162 / 162) ≤ (-37740014) := by
    have h := abs_le.mp (log_approx_of_series (d := 162) (k := 7) (a := 50875963 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-3665352964 : ℝ) * (-Real.log 163 / 163) ≤ 114544534 := by
    have h := abs_le.mp (log_approx_of_series (d := 163) (k := 7) (a := 50937502 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (1856667288 : ℝ) * (-Real.log 164 / 164) ≤ (-57735179) := by
    have h := abs_le.mp (log_approx_of_series (d := 164) (k := 7) (a := 50998664 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-4678555200 : ℝ) * (-Real.log 165 / 165) ≤ 144781308 := by
    have h := abs_le.mp (log_approx_of_series (d := 165) (k := 7) (a := 51059455 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope11 :
    weightSum weights11 (fun d => -Real.log d / d) ≤ 681250039 := by
  have h0 : (2160733190 : ℝ) * (-Real.log 166 / 166) ≤ (-66538708) := by
    have h := abs_le.mp (log_approx_of_series (d := 166) (k := 7) (a := 51119878 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-4065510124 : ℝ) * (-Real.log 167 / 167) ≤ 124596780 := by
    have h := abs_le.mp (log_approx_of_series (d := 167) (k := 7) (a := 51179938 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-5603931680 : ℝ) * (-Real.log 170 / 170) ≤ 169301317 := by
    have h := abs_le.mp (log_approx_of_series (d := 170) (k := 7) (a := 51357984 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-2290777560 : ℝ) * (-Real.log 171 / 171) ≤ 68880915 := by
    have h := abs_le.mp (log_approx_of_series (d := 171) (k := 7) (a := 51416635 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-6545593422 : ℝ) * (-Real.log 174 / 174) ≤ 194078922 := by
    have h := abs_le.mp (log_approx_of_series (d := 174) (k := 7) (a := 51590552 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (3639298062 : ℝ) * (-Real.log 177 / 177) ≤ (-106424786) := by
    have h := abs_le.mp (log_approx_of_series (d := 177) (k := 7) (a := 51761496 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (1020761648 : ℝ) * (-Real.log 178 / 178) ≤ (-29714964) := by
    have h := abs_le.mp (log_approx_of_series (d := 178) (k := 7) (a := 51817834 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-519099126 : ℝ) * (-Real.log 182 / 182) ≤ 14843117 := by
    have h := abs_le.mp (log_approx_of_series (d := 182) (k := 7) (a := 52040065 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (-387103800 : ℝ) * (-Real.log 184 / 184) ≤ 10971523 := by
    have h := abs_le.mp (log_approx_of_series (d := 184) (k := 7) (a := 52149355 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (1209308555 : ℝ) * (-Real.log 185 / 185) ≤ (-34123781) := by
    have h := abs_le.mp (log_approx_of_series (d := 185) (k := 7) (a := 52203555 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-3493272696 : ℝ) * (-Real.log 186 / 186) ≤ 98146808 := by
    have h := abs_le.mp (log_approx_of_series (d := 186) (k := 7) (a := 52257463 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-8590278100 : ℝ) * (-Real.log 190 / 190) ≤ 237232896 := by
    have h := abs_le.mp (log_approx_of_series (d := 190) (k := 7) (a := 52470235 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope12 :
    weightSum weights12 (fun d => -Real.log d / d) ≤ (-386858311) := by
  have h0 : (-694366175 : ℝ) * (-Real.log 191 / 191) ≤ 19094608 := by
    have h := abs_le.mp (log_approx_of_series (d := 191) (k := 7) (a := 52522728 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (175633860 : ℝ) * (-Real.log 193 / 193) ≤ (-4789062) := by
    have h := abs_le.mp (log_approx_of_series (d := 193) (k := 8) (a := 52626905 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (4277673422 : ℝ) * (-Real.log 194 / 194) ≤ (-116153351) := by
    have h := abs_le.mp (log_approx_of_series (d := 194) (k := 8) (a := 52678584 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-3551122185 : ℝ) * (-Real.log 195 / 195) ≤ 96027804 := by
    have h := abs_le.mp (log_approx_of_series (d := 195) (k := 8) (a := 52729998 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (781201924 : ℝ) * (-Real.log 197 / 197) ≤ (-20950106) := by
    have h := abs_le.mp (log_approx_of_series (d := 197) (k := 8) (a := 52832039 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (1248487416 : ℝ) * (-Real.log 198 / 198) ≤ (-33344495) := by
    have h := abs_le.mp (log_approx_of_series (d := 198) (k := 8) (a := 52882671 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (34051089 : ℝ) * (-Real.log 199 / 199) ≤ (-905725) := by
    have h := abs_le.mp (log_approx_of_series (d := 199) (k := 8) (a := 52933049 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (392057200 : ℝ) * (-Real.log 200 / 200) ≤ (-10386021) := by
    have h := abs_le.mp (log_approx_of_series (d := 200) (k := 8) (a := 52983174 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (609173112 : ℝ) * (-Real.log 201 / 201) ≤ (-16072487) := by
    have h := abs_le.mp (log_approx_of_series (d := 201) (k := 8) (a := 53033050 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (5703492826 : ℝ) * (-Real.log 202 / 202) ≤ (-149876714) := by
    have h := abs_le.mp (log_approx_of_series (d := 202) (k := 8) (a := 53082677 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (6105445864 : ℝ) * (-Real.log 203 / 203) ≤ (-159797443) := by
    have h := abs_le.mp (log_approx_of_series (d := 203) (k := 8) (a := 53132060 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-394890552 : ℝ) * (-Real.log 204 / 204) ≤ 10294681 := by
    have h := abs_le.mp (log_approx_of_series (d := 204) (k := 8) (a := 53181200 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope13 :
    weightSum weights13 (fun d => -Real.log d / d) ≤ (-733098496) := by
  have h0 : (194622490 : ℝ) * (-Real.log 205 / 205) ≤ (-5053453) := by
    have h := abs_le.mp (log_approx_of_series (d := 205) (k := 8) (a := 53230100 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (2020679338 : ℝ) * (-Real.log 206 / 206) ≤ (-52260812) := by
    have h := abs_le.mp (log_approx_of_series (d := 206) (k := 8) (a := 53278762 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-5173612686 : ℝ) * (-Real.log 207 / 207) ≤ 133284730 := by
    have h := abs_le.mp (log_approx_of_series (d := 207) (k := 8) (a := 53327188 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (9294438720 : ℝ) * (-Real.log 210 / 210) ≤ (-236654445) := by
    have h := abs_le.mp (log_approx_of_series (d := 210) (k := 8) (a := 53471075 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (1748627940 : ℝ) * (-Real.log 212 / 212) ≤ (-44181611) := by
    have h := abs_le.mp (log_approx_of_series (d := 212) (k := 8) (a := 53565863 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (960682398 : ℝ) * (-Real.log 213 / 213) ≤ (-24180295) := by
    have h := abs_le.mp (log_approx_of_series (d := 213) (k := 8) (a := 53612922 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (1337986495 : ℝ) * (-Real.log 215 / 215) ≤ (-33421894) := by
    have h := abs_le.mp (log_approx_of_series (d := 215) (k := 8) (a := 53706380 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (4172404824 : ℝ) * (-Real.log 216 / 216) ≤ (-103830649) := by
    have h := abs_le.mp (log_approx_of_series (d := 216) (k := 8) (a := 53752784 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (6284908938 : ℝ) * (-Real.log 217 / 217) ≤ (-155813533) := by
    have h := abs_le.mp (log_approx_of_series (d := 217) (k := 8) (a := 53798974 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (535997908 : ℝ) * (-Real.log 218 / 218) ≤ (-13238644) := by
    have h := abs_le.mp (log_approx_of_series (d := 218) (k := 8) (a := 53844951 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (1652968638 : ℝ) * (-Real.log 219 / 219) ≤ (-40674891) := by
    have h := abs_le.mp (log_approx_of_series (d := 219) (k := 8) (a := 53890717 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (6406949780 : ℝ) * (-Real.log 220 / 220) ≤ (-157072999) := by
    have h := abs_le.mp (log_approx_of_series (d := 220) (k := 8) (a := 53936275 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope14 :
    weightSum weights14 (fun d => -Real.log d / d) ≤ 544447561 := by
  have h0 : (2232755928 : ℝ) * (-Real.log 221 / 221) ≤ (-54536454) := by
    have h := abs_le.mp (log_approx_of_series (d := 221) (k := 8) (a := 53981627 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-2980992690 : ℝ) * (-Real.log 222 / 222) ≤ 72547928 := by
    have h := abs_le.mp (log_approx_of_series (d := 222) (k := 8) (a := 54026774 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-6463497562 : ℝ) * (-Real.log 223 / 223) ≤ 156725956 := by
    have h := abs_le.mp (log_approx_of_series (d := 223) (k := 8) (a := 54071718 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (1065049875 : ℝ) * (-Real.log 225 / 225) ≤ (-25636935) := by
    have h := abs_le.mp (log_approx_of_series (d := 225) (k := 8) (a := 54161004 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-1186727171 : ℝ) * (-Real.log 227 / 227) ≤ 28361473 := by
    have h := abs_le.mp (log_approx_of_series (d := 227) (k := 8) (a := 54249500 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-3390500840 : ℝ) * (-Real.log 230 / 230) ≤ 80165877 := by
    have h := abs_le.mp (log_approx_of_series (d := 230) (k := 8) (a := 54380793 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-3154957113 : ℝ) * (-Real.log 231 / 231) ≤ 74332944 := by
    have h := abs_le.mp (log_approx_of_series (d := 231) (k := 8) (a := 54424177 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-2017816598 : ℝ) * (-Real.log 238 / 238) ≤ 46395969 := by
    have h := abs_le.mp (log_approx_of_series (d := 238) (k := 8) (a := 54722707 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (1413500400 : ℝ) * (-Real.log 240 / 240) ≤ (-32278099) := by
    have h := abs_le.mp (log_approx_of_series (d := 240) (k := 8) (a := 54806389 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-1082872732 : ℝ) * (-Real.log 244 / 244) ≤ 24396893 := by
    have h := abs_le.mp (log_approx_of_series (d := 244) (k := 8) (a := 54971682 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-4030376665 : ℝ) * (-Real.log 245 / 245) ≤ 90500187 := by
    have h := abs_le.mp (log_approx_of_series (d := 245) (k := 8) (a := 55012582 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-3729783612 : ℝ) * (-Real.log 246 / 246) ≤ 83471822 := by
    have h := abs_le.mp (log_approx_of_series (d := 246) (k := 8) (a := 55053315 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights14, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope15 :
    weightSum weights15 (fun d => -Real.log d / d) ≤ (-130459257) := by
  have h0 : (-449003763 : ℝ) * (-Real.log 247 / 247) ≤ 10015308 := by
    have h := abs_le.mp (log_approx_of_series (d := 247) (k := 8) (a := 55093883 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (861893676 : ℝ) * (-Real.log 252 / 252) ≤ (-18911483) := by
    have h := abs_le.mp (log_approx_of_series (d := 252) (k := 8) (a := 55294291 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (1386851938 : ℝ) * (-Real.log 254 / 254) ≤ (-30233559) := by
    have h := abs_le.mp (log_approx_of_series (d := 254) (k := 8) (a := 55373343 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-1191948030 : ℝ) * (-Real.log 255 / 255) ≤ 25902029 := by
    have h := abs_le.mp (log_approx_of_series (d := 255) (k := 8) (a := 55412635 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-1036033280 : ℝ) * (-Real.log 256 / 256) ≤ 22441766 := by
    have h := abs_le.mp (log_approx_of_series (d := 256) (k := 8) (a := 55451774 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-363345315 : ℝ) * (-Real.log 257 / 257) ≤ 7845398 := by
    have h := abs_le.mp (log_approx_of_series (d := 257) (k := 8) (a := 55490761 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-1324310085 : ℝ) * (-Real.log 261 / 261) ≤ 28234801 := by
    have h := abs_le.mp (log_approx_of_series (d := 261) (k := 8) (a := 55645204 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (1336585462 : ℝ) * (-Real.log 263 / 263) ≤ (-28317590) := by
    have h := abs_le.mp (log_approx_of_series (d := 263) (k := 8) (a := 55721540 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (3927056200 : ℝ) * (-Real.log 265 / 265) ≤ (-82684980) := by
    have h := abs_le.mp (log_approx_of_series (d := 265) (k := 8) (a := 55797298 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (1919960576 : ℝ) * (-Real.log 268 / 268) ≤ (-40053293) := by
    have h := abs_le.mp (log_approx_of_series (d := 268) (k := 8) (a := 55909870 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (520687698 : ℝ) * (-Real.log 269 / 269) ≤ (-10829164) := by
    have h := abs_le.mp (log_approx_of_series (d := 269) (k := 8) (a := 55947114 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (672927184 : ℝ) * (-Real.log 272 / 272) ≤ (-13868490) := by
    have h := abs_le.mp (log_approx_of_series (d := 272) (k := 8) (a := 56058021 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope16 :
    weightSum weights16 (fun d => -Real.log d / d) ≤ 193347788 := by
  have h0 : (53546484 : ℝ) * (-Real.log 276 / 276) ≤ (-1090388) := by
    have h := abs_le.mp (log_approx_of_series (d := 276) (k := 8) (a := 56204009 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (2133216888 : ℝ) * (-Real.log 277 / 277) ≤ (-43310598) := by
    have h := abs_le.mp (log_approx_of_series (d := 277) (k := 8) (a := 56240175 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-8076186720 : ℝ) * (-Real.log 282 / 282) ≤ 161581216 := by
    have h := abs_le.mp (log_approx_of_series (d := 282) (k := 8) (a := 56419071 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (4009468548 : ℝ) * (-Real.log 284 / 284) ≤ (-79749941) := by
    have h := abs_le.mp (log_approx_of_series (d := 284) (k := 8) (a := 56489742 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-5174929965 : ℝ) * (-Real.log 285 / 285) ≤ 102637731 := by
    have h := abs_le.mp (log_approx_of_series (d := 285) (k := 8) (a := 56524892 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-2362569680 : ℝ) * (-Real.log 290 / 290) ≤ 46192156 := by
    have h := abs_le.mp (log_approx_of_series (d := 290) (k := 8) (a := 56698809 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (1909316700 : ℝ) * (-Real.log 295 / 295) ≤ (-36806936) := by
    have h := abs_le.mp (log_approx_of_series (d := 295) (k := 8) (a := 56869754 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-117163233 : ℝ) * (-Real.log 297 / 297) ≤ 2246155 := by
    have h := abs_le.mp (log_approx_of_series (d := 297) (k := 8) (a := 56937321 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (1161199316 : ℝ) * (-Real.log 298 / 298) ≤ (-22199144) := by
    have h := abs_le.mp (log_approx_of_series (d := 298) (k := 8) (a := 56970935 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-1425785686 : ℝ) * (-Real.log 299 / 299) ≤ 27183122 := by
    have h := abs_le.mp (log_approx_of_series (d := 299) (k := 8) (a := 57004436 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-2028486558 : ℝ) * (-Real.log 301 / 301) ≤ 38461792 := by
    have h := abs_le.mp (log_approx_of_series (d := 301) (k := 8) (a := 57071103 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (95316831 : ℝ) * (-Real.log 303 / 303) ≤ (-1797377) := by
    have h := abs_le.mp (log_approx_of_series (d := 303) (k := 8) (a := 57137328 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights16, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope17 :
    weightSum weights17 (fun d => -Real.log d / d) ≤ (-217530573) := by
  have h0 : (4201407635 : ℝ) * (-Real.log 305 / 305) ≤ (-78796529) := by
    have h := abs_le.mp (log_approx_of_series (d := 305) (k := 8) (a := 57203118 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (3152427300 : ℝ) * (-Real.log 306 / 306) ≤ (-58963629) := by
    have h := abs_le.mp (log_approx_of_series (d := 306) (k := 8) (a := 57235851 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (1985003363 : ℝ) * (-Real.log 307 / 307) ≤ (-37028056) := by
    have h := abs_le.mp (log_approx_of_series (d := 307) (k := 8) (a := 57268477 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (4212978306 : ℝ) * (-Real.log 309 / 309) ≤ (-78168353) := by
    have h := abs_le.mp (log_approx_of_series (d := 309) (k := 8) (a := 57333413 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-1539634530 : ℝ) * (-Real.log 310 / 310) ≤ 28491545 := by
    have h := abs_le.mp (log_approx_of_series (d := 310) (k := 8) (a := 57365723 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (515773582 : ℝ) * (-Real.log 317 / 317) ≤ (-9369835) := by
    have h := abs_le.mp (log_approx_of_series (d := 317) (k := 8) (a := 57589018 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-1217704833 : ℝ) * (-Real.log 321 / 321) ≤ 21894186 := by
    have h := abs_le.mp (log_approx_of_series (d := 321) (k := 8) (a := 57714411 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-692767222 : ℝ) * (-Real.log 322 / 322) ≤ 12423880 := by
    have h := abs_le.mp (log_approx_of_series (d := 322) (k := 8) (a := 57745515 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (-1048762404 : ℝ) * (-Real.log 324 / 324) ≤ 18712134 := by
    have h := abs_le.mp (log_approx_of_series (d := 324) (k := 8) (a := 57807435 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (649366856 : ℝ) * (-Real.log 328 / 328) ≤ (-11468677) := by
    have h := abs_le.mp (log_approx_of_series (d := 328) (k := 8) (a := 57930136 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (1879558576 : ℝ) * (-Real.log 329 / 329) ≤ (-33111981) := by
    have h := abs_le.mp (log_approx_of_series (d := 329) (k := 8) (a := 57960577 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-448090588 : ℝ) * (-Real.log 331 / 331) ≤ 7854742 := by
    have h := abs_le.mp (log_approx_of_series (d := 331) (k := 8) (a := 58021184 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights17, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope18 :
    weightSum weights18 (fun d => -Real.log d / d) ≤ 45713429 := by
  have h0 : (102744819 : ℝ) * (-Real.log 333 / 333) ≤ (-1792030) := by
    have h := abs_le.mp (log_approx_of_series (d := 333) (k := 8) (a := 58081425 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-1764163284 : ℝ) * (-Real.log 334 / 334) ≤ 30694545 := by
    have h := abs_le.mp (log_approx_of_series (d := 334) (k := 8) (a := 58111410 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (438578448 : ℝ) * (-Real.log 336 / 336) ≤ (-7592903) := by
    have h := abs_le.mp (log_approx_of_series (d := 336) (k := 8) (a := 58171111 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-1793450981 : ℝ) * (-Real.log 337 / 337) ≤ 30973926 := by
    have h := abs_le.mp (log_approx_of_series (d := 337) (k := 8) (a := 58200829 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-1405766336 : ℝ) * (-Real.log 338 / 338) ≤ 24218884 := by
    have h := abs_le.mp (log_approx_of_series (d := 338) (k := 8) (a := 58230459 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (1643511903 : ℝ) * (-Real.log 341 / 341) ≤ (-28107342) := by
    have h := abs_le.mp (log_approx_of_series (d := 341) (k := 8) (a := 58318824 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (2064910500 : ℝ) * (-Real.log 342 / 342) ≤ (-35228524) := by
    have h := abs_le.mp (log_approx_of_series (d := 342) (k := 8) (a := 58348107 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (450969883 : ℝ) * (-Real.log 343 / 343) ≤ (-7675205) := by
    have h := abs_le.mp (log_approx_of_series (d := 343) (k := 8) (a := 58377304 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (2710932592 : ℝ) * (-Real.log 344 / 344) ≤ (-46027077) := by
    have h := abs_le.mp (log_approx_of_series (d := 344) (k := 8) (a := 58406416 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (212439960 : ℝ) * (-Real.log 345 / 345) ≤ (-3598206) := by
    have h := abs_le.mp (log_approx_of_series (d := 345) (k := 8) (a := 58435444 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-6790381581 : ℝ) * (-Real.log 347 / 347) ≤ 114466357 := by
    have h := abs_le.mp (log_approx_of_series (d := 347) (k := 8) (a := 58493247 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (1470961800 : ℝ) * (-Real.log 350 / 350) ≤ (-24618996) := by
    have h := abs_le.mp (log_approx_of_series (d := 350) (k := 8) (a := 58579331 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights18, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope19 :
    weightSum weights19 (fun d => -Real.log d / d) ≤ 46988059 := by
  have h0 : (381552093 : ℝ) * (-Real.log 351 / 351) ≤ (-6370817) := by
    have h := abs_le.mp (log_approx_of_series (d := 351) (k := 8) (a := 58607862 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (203102600 : ℝ) * (-Real.log 355 / 355) ≤ (-3359498) := by
    have h := abs_le.mp (log_approx_of_series (d := 355) (k := 8) (a := 58721177 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-695426420 : ℝ) * (-Real.log 356 / 356) ≤ 11476550 := by
    have h := abs_le.mp (log_approx_of_series (d := 356) (k := 8) (a := 58749306 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-1942559094 : ℝ) * (-Real.log 357 / 357) ≤ 31983315 := by
    have h := abs_le.mp (log_approx_of_series (d := 357) (k := 8) (a := 58777357 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-1168371306 : ℝ) * (-Real.log 358 / 358) ≤ 19192075 := by
    have h := abs_le.mp (log_approx_of_series (d := 358) (k := 8) (a := 58805329 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (2125679549 : ℝ) * (-Real.log 361 / 361) ≤ (-34674943) := by
    have h := abs_le.mp (log_approx_of_series (d := 361) (k := 8) (a := 58888778 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (26620394 : ℝ) * (-Real.log 362 / 362) ≤ (-433246) := by
    have h := abs_le.mp (log_approx_of_series (d := 362) (k := 8) (a := 58916440 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-1480812788 : ℝ) * (-Real.log 364 / 364) ≤ 23991013 := by
    have h := abs_le.mp (log_approx_of_series (d := 364) (k := 8) (a := 58971537 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (-547176256 : ℝ) * (-Real.log 368 / 368) ≤ 8784830 := by
    have h := abs_le.mp (log_approx_of_series (d := 368) (k := 8) (a := 59080827 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-343308570 : ℝ) * (-Real.log 370 / 370) ≤ 5487002 := by
    have h := abs_le.mp (log_approx_of_series (d := 370) (k := 8) (a := 59135027 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-375014880 : ℝ) * (-Real.log 376 / 376) ≤ 5914153 := by
    have h := abs_le.mp (log_approx_of_series (d := 376) (k := 8) (a := 59295887 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (955534104 : ℝ) * (-Real.log 378 / 378) ≤ (-15002375) := by
    have h := abs_le.mp (log_approx_of_series (d := 378) (k := 8) (a := 59348937 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights19, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope20 :
    weightSum weights20 (fun d => -Real.log d / d) ≤ 96510416 := by
  have h0 : (1454160795 : ℝ) * (-Real.log 381 / 381) ≤ (-22681468) := by
    have h := abs_le.mp (log_approx_of_series (d := 381) (k := 8) (a := 59427988 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (694366366 : ℝ) * (-Real.log 382 / 382) ≤ (-10806885) := by
    have h := abs_le.mp (log_approx_of_series (d := 382) (k := 8) (a := 59454200 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-4763915695 : ℝ) * (-Real.log 385 / 385) ≤ 73665526 := by
    have h := abs_le.mp (log_approx_of_series (d := 385) (k := 9) (a := 59532437 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (6108759540 : ℝ) * (-Real.log 390 / 390) ≤ (-93449092) := by
    have h := abs_le.mp (log_approx_of_series (d := 390) (k := 9) (a := 59661469 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (261353002 : ℝ) * (-Real.log 391 / 391) ≤ (-3989548) := by
    have h := abs_le.mp (log_approx_of_series (d := 391) (k := 9) (a := 59687077 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-847723682 : ℝ) * (-Real.log 398 / 398) ≤ 12751111 := by
    have h := abs_le.mp (log_approx_of_series (d := 398) (k := 9) (a := 59864521 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-2738042190 : ℝ) * (-Real.log 405 / 405) ≤ 40590544 := by
    have h := abs_le.mp (log_approx_of_series (d := 405) (k := 9) (a := 60038871 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-1941611770 : ℝ) * (-Real.log 406 / 406) ≤ 28724632 := by
    have h := abs_le.mp (log_approx_of_series (d := 406) (k := 9) (a := 60063532 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (156667150 : ℝ) * (-Real.log 410 / 410) ≤ (-2298825) := by
    have h := abs_le.mp (log_approx_of_series (d := 410) (k := 9) (a := 60161572 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (62986560 : ℝ) * (-Real.log 416 / 416) ≤ (-913090) := by
    have h := abs_le.mp (log_approx_of_series (d := 416) (k := 9) (a := 60306853 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (467786993 : ℝ) * (-Real.log 421 / 421) ≤ (-6714057) := by
    have h := abs_le.mp (log_approx_of_series (d := 421) (k := 9) (a := 60426328 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-5743632330 : ℝ) * (-Real.log 426 / 426) ≤ 81631568 := by
    have h := abs_le.mp (log_approx_of_series (d := 426) (k := 9) (a := 60544393 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights20, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope21 :
    weightSum weights21 (fun d => -Real.log d / d) ≤ 115451194 := by
  have h0 : (-359710888 : ℝ) * (-Real.log 428 / 428) ≤ 5092450 := by
    have h := abs_le.mp (log_approx_of_series (d := 428) (k := 9) (a := 60591232 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-263387982 : ℝ) * (-Real.log 429 / 429) ≤ 3721542 := by
    have h := abs_le.mp (log_approx_of_series (d := 429) (k := 9) (a := 60614569 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-2055294668 : ℝ) * (-Real.log 434 / 434) ≤ 28760603 := by
    have h := abs_le.mp (log_approx_of_series (d := 434) (k := 9) (a := 60730445 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-3412555425 : ℝ) * (-Real.log 435 / 435) ≤ 47661601 := by
    have h := abs_le.mp (log_approx_of_series (d := 435) (k := 9) (a := 60753460 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-2321904484 : ℝ) * (-Real.log 436 / 436) ≤ 32366828 := by
    have h := abs_le.mp (log_approx_of_series (d := 436) (k := 9) (a := 60776422 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-1652968638 : ℝ) * (-Real.log 438 / 438) ≤ 22954070 := by
    have h := abs_le.mp (log_approx_of_series (d := 438) (k := 9) (a := 60822189 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-186964832 : ℝ) * (-Real.log 439 / 439) ≤ 2591358 := by
    have h := abs_le.mp (log_approx_of_series (d := 439) (k := 9) (a := 60844994 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-2094149148 : ℝ) * (-Real.log 442 / 442) ≤ 28860455 := by
    have h := abs_le.mp (log_approx_of_series (d := 442) (k := 9) (a := 60913099 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (1783121380 : ℝ) * (-Real.log 446 / 446) ≤ (-24388858) := by
    have h := abs_le.mp (log_approx_of_series (d := 446) (k := 9) (a := 61003190 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (6056856036 : ℝ) * (-Real.log 451 / 451) ≤ (-82074660) := by
    have h := abs_le.mp (log_approx_of_series (d := 451) (k := 9) (a := 61114673 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (635510076 : ℝ) * (-Real.log 453 / 453) ≤ (-8579795) := by
    have h := abs_le.mp (log_approx_of_series (d := 453) (k := 9) (a := 61158921 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-4347911750 : ℝ) * (-Real.log 455 / 455) ≤ 58485600 := by
    have h := abs_le.mp (log_approx_of_series (d := 455) (k := 9) (a := 61202974 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights21, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope22 :
    weightSum weights22 (fun d => -Real.log d / d) ≤ 18642621 := by
  have h0 : (17266755 : ℝ) * (-Real.log 461 / 461) ≤ (-229722) := by
    have h := abs_le.mp (log_approx_of_series (d := 461) (k := 9) (a := 61333980 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (2069644962 : ℝ) * (-Real.log 462 / 462) ≤ (-27485355) := by
    have h := abs_le.mp (log_approx_of_series (d := 462) (k := 9) (a := 61355649 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (1085231256 : ℝ) * (-Real.log 463 / 463) ≤ (-14386057) := by
    have h := abs_le.mp (log_approx_of_series (d := 463) (k := 9) (a := 61377271 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (1901862224 : ℝ) * (-Real.log 464 / 464) ≤ (-25166000) := by
    have h := abs_le.mp (log_approx_of_series (d := 464) (k := 9) (a := 61398846 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-8479702850 : ℝ) * (-Real.log 475 / 475) ≤ 110029318 := by
    have h := abs_le.mp (log_approx_of_series (d := 475) (k := 9) (a := 61633148 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-3095705673 : ℝ) * (-Real.log 477 / 477) ≤ 40027517 := by
    have h := abs_le.mp (log_approx_of_series (d := 477) (k := 9) (a := 61675165 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-527915959 : ℝ) * (-Real.log 479 / 479) ≤ 6802072 := by
    have h := abs_le.mp (log_approx_of_series (d := 479) (k := 9) (a := 61717006 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (5168592102 : ℝ) * (-Real.log 489 / 489) ≤ (-65450468) := by
    have h := abs_le.mp (log_approx_of_series (d := 489) (k := 9) (a := 61923625 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (139735260 : ℝ) * (-Real.log 490 / 490) ≤ (-1766454) := by
    have h := abs_le.mp (log_approx_of_series (d := 490) (k := 9) (a := 61944054 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (1093671200 : ℝ) * (-Real.log 493 / 493) ≤ (-13754987) := by
    have h := abs_le.mp (log_approx_of_series (d := 493) (k := 9) (a := 62005092 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (105338900 : ℝ) * (-Real.log 499 / 499) ≤ (-1311460) := by
    have h := abs_le.mp (log_approx_of_series (d := 499) (k := 9) (a := 62126061 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-911886500 : ℝ) * (-Real.log 500 / 500) ≤ 11334217 := by
    have h := abs_le.mp (log_approx_of_series (d := 500) (k := 9) (a := 62146081 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights22, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope23 :
    weightSum weights23 (fun d => -Real.log d / d) ≤ 28022793 := by
  have h0 : (-241830360 : ℝ) * (-Real.log 505 / 505) ≤ 2980815 := by
    have h := abs_le.mp (log_approx_of_series (d := 505) (k := 9) (a := 62245584 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-279219603 : ℝ) * (-Real.log 507 / 507) ≤ 3430277 := by
    have h := abs_le.mp (log_approx_of_series (d := 507) (k := 9) (a := 62285110 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-2194831780 : ℝ) * (-Real.log 508 / 508) ≤ 26919446 := by
    have h := abs_le.mp (log_approx_of_series (d := 508) (k := 9) (a := 62304814 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (1729523070 : ℝ) * (-Real.log 513 / 513) ≤ (-21038066) := by
    have h := abs_le.mp (log_approx_of_series (d := 513) (k := 9) (a := 62402758 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (1749311315 : ℝ) * (-Real.log 515 / 515) ≤ (-21209353) := by
    have h := abs_le.mp (log_approx_of_series (d := 515) (k := 9) (a := 62441669 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-2496729830 : ℝ) * (-Real.log 530 / 530) ≤ 29550810 := by
    have h := abs_le.mp (log_approx_of_series (d := 530) (k := 9) (a := 62728770 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (218867430 : ℝ) * (-Real.log 535 / 535) ≤ (-2570021) := by
    have h := abs_le.mp (log_approx_of_series (d := 535) (k := 9) (a := 62822667 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (785814480 : ℝ) * (-Real.log 540 / 540) ≤ (-9155421) := by
    have h := abs_le.mp (log_approx_of_series (d := 540) (k := 9) (a := 62915691 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (-2386077254 : ℝ) * (-Real.log 541 / 541) ≤ 27757530 := by
    have h := abs_le.mp (log_approx_of_series (d := 541) (k := 9) (a := 62934193 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-722996564 : ℝ) * (-Real.log 542 / 542) ≤ 8397654 := by
    have h := abs_le.mp (log_approx_of_series (d := 542) (k := 9) (a := 62952660 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (1186918343 : ℝ) * (-Real.log 547 / 547) ≤ (-13679611) := by
    have h := abs_le.mp (log_approx_of_series (d := 547) (k := 9) (a := 63044488 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (292090576 : ℝ) * (-Real.log 548 / 548) ≤ (-3361267) := by
    have h := abs_le.mp (log_approx_of_series (d := 548) (k := 9) (a := 63062753 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights23, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope24 :
    weightSum weights24 (fun d => -Real.log d / d) ≤ 92584054 := by
  have h0 : (2549574527 : ℝ) * (-Real.log 551 / 551) ≤ (-29205051) := by
    have h := abs_le.mp (log_approx_of_series (d := 551) (k := 9) (a := 63117348 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-3532636062 : ℝ) * (-Real.log 558 / 558) ≤ 40039448 := by
    have h := abs_le.mp (log_approx_of_series (d := 558) (k := 9) (a := 63243590 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-533457680 : ℝ) * (-Real.log 560 / 560) ≤ 6028107 := by
    have h := abs_le.mp (log_approx_of_series (d := 560) (k := 9) (a := 63279368 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-4513418427 : ℝ) * (-Real.log 563 / 563) ≤ 50772988 := by
    have h := abs_le.mp (log_approx_of_series (d := 563) (k := 9) (a := 63332796 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (2686121580 : ℝ) * (-Real.log 570 / 570) ≤ (-29903302) := by
    have h := abs_le.mp (log_approx_of_series (d := 570) (k := 9) (a := 63456364 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (292334299 : ℝ) * (-Real.log 571 / 571) ≤ (-3249615) := by
    have h := abs_le.mp (log_approx_of_series (d := 571) (k := 9) (a := 63473892 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-2203319090 : ℝ) * (-Real.log 574 / 574) ≤ 24385175 := by
    have h := abs_le.mp (log_approx_of_series (d := 574) (k := 9) (a := 63526294 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h7 : (-17266725 : ℝ) * (-Real.log 577 / 577) ≤ 190262 := by
    have h := abs_le.mp (log_approx_of_series (d := 577) (k := 9) (a := 63578423 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h8 : (879692781 : ℝ) * (-Real.log 583 / 583) ≤ (-9608851) := by
    have h := abs_le.mp (log_approx_of_series (d := 583) (k := 9) (a := 63681872 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h9 : (-2446415220 : ℝ) * (-Real.log 586 / 586) ≤ 26607562 := by
    have h := abs_le.mp (log_approx_of_series (d := 586) (k := 9) (a := 63733198 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h10 : (-29017862 : ℝ) * (-Real.log 593 / 593) ≤ 312458 := by
    have h := abs_le.mp (log_approx_of_series (d := 593) (k := 9) (a := 63851944 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h11 : (-1514432586 : ℝ) * (-Real.log 597 / 597) ≤ 16214873 := by
    have h := abs_le.mp (log_approx_of_series (d := 597) (k := 9) (a := 63919171 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights24, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem slope25 :
    weightSum weights25 (fun d => -Real.log d / d) ≤ 153899355 := by
  have h0 : (-906507432 : ℝ) * (-Real.log 599 / 599) ≤ 9678536 := by
    have h := abs_le.mp (log_approx_of_series (d := 599) (k := 9) (a := 63952616 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h1 : (-1506311156 : ℝ) * (-Real.log 602 / 602) ≤ 16014834 := by
    have h := abs_le.mp (log_approx_of_series (d := 602) (k := 9) (a := 64002574 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h2 : (-3337567863 : ℝ) * (-Real.log 609 / 609) ≤ 35139922 := by
    have h := abs_le.mp (log_approx_of_series (d := 609) (k := 9) (a := 64118183 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h3 : (-90964909 : ℝ) * (-Real.log 613 / 613) ≤ 952456 := by
    have h := abs_le.mp (log_approx_of_series (d := 613) (k := 9) (a := 64183649 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h4 : (-1985003670 : ℝ) * (-Real.log 614 / 614) ≤ 20755557 := by
    have h := abs_le.mp (log_approx_of_series (d := 614) (k := 9) (a := 64199949 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h5 : (-3149297718 : ℝ) * (-Real.log 618 / 618) ≤ 32749581 := by
    have h := abs_le.mp (log_approx_of_series (d := 618) (k := 9) (a := 64264885 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  have h6 : (-3722849520 : ℝ) * (-Real.log 620 / 620) ≤ 38608469 := by
    have h := abs_le.mp (log_approx_of_series (d := 620) (k := 9) (a := 64297195 / 10000000)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ]))
    linarith only [h.1, h.2]
  simp only [weightSum, weights25, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat]
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem weightSum_append (as bs : FloorWeights) (f : ℕ → ℝ) :
    weightSum (as ++ bs) f = weightSum as f + weightSum bs f := by
  simp only [weightSum, List.map_append, List.sum_append]

private theorem weights_slope :
    weightSum certificateWeights (fun d => -Real.log d / d) ≤ 8739723466 := by
  simp only [certificateWeights, weightSum_append]
  linarith only [slope00, slope01, slope02, slope03, slope04, slope05, slope06, slope07, slope08, slope09, slope10, slope11, slope12, slope13, slope14, slope15, slope16, slope17, slope18, slope19, slope20, slope21, slope22, slope23, slope24, slope25]

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock000 : checkFloors certificateWeights 8589934592 1 240 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock001 : checkFloors certificateWeights 8589934592 241 480 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock002 : checkFloors certificateWeights 8589934592 481 720 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock003 : checkFloors certificateWeights 8589934592 721 960 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock004 : checkFloors certificateWeights 8589934592 961 1200 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock005 : checkFloors certificateWeights 8589934592 1201 1440 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock006 : checkFloors certificateWeights 8589934592 1441 1680 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock007 : checkFloors certificateWeights 8589934592 1681 1920 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock008 : checkFloors certificateWeights 8589934592 1921 2160 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock009 : checkFloors certificateWeights 8589934592 2161 2400 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock010 : checkFloors certificateWeights 8589934592 2401 2640 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock011 : checkFloors certificateWeights 8589934592 2641 2880 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock012 : checkFloors certificateWeights 8589934592 2881 3120 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock013 : checkFloors certificateWeights 8589934592 3121 3360 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock014 : checkFloors certificateWeights 8589934592 3361 3600 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock015 : checkFloors certificateWeights 8589934592 3601 3840 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock016 : checkFloors certificateWeights 8589934592 3841 4080 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock017 : checkFloors certificateWeights 8589934592 4081 4320 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock018 : checkFloors certificateWeights 8589934592 4321 4560 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock019 : checkFloors certificateWeights 8589934592 4561 4800 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock020 : checkFloors certificateWeights 8589934592 4801 5040 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkInitialBlock021 : checkFloors certificateWeights 8589934592 5041 5199 8 = true := rfl

private theorem checkInitial (q : ℕ) (hl : 1 ≤ q) (hu : q < 5200) :
    8589934592 ≤ floorValue certificateWeights q := by
  by_cases h11 : q < 2641
  ·
    by_cases h5 : q < 1201
    ·
      by_cases h2 : q < 481
      ·
        by_cases h1 : q < 241
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock000 q (by omega)
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock001 q (by omega)
      ·
        by_cases h3 : q < 721
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock002 q (by omega)
        ·
          by_cases h4 : q < 961
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock003 q (by omega)
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock004 q (by omega)
    ·
      by_cases h8 : q < 1921
      ·
        by_cases h6 : q < 1441
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock005 q (by omega)
        ·
          by_cases h7 : q < 1681
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock006 q (by omega)
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock007 q (by omega)
      ·
        by_cases h9 : q < 2161
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock008 q (by omega)
        ·
          by_cases h10 : q < 2401
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock009 q (by omega)
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock010 q (by omega)
  ·
    by_cases h16 : q < 3841
    ·
      by_cases h13 : q < 3121
      ·
        by_cases h12 : q < 2881
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock011 q (by omega)
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock012 q (by omega)
      ·
        by_cases h14 : q < 3361
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock013 q (by omega)
        ·
          by_cases h15 : q < 3601
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock014 q (by omega)
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock015 q (by omega)
    ·
      by_cases h19 : q < 4561
      ·
        by_cases h17 : q < 4081
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock016 q (by omega)
        ·
          by_cases h18 : q < 4321
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock017 q (by omega)
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock018 q (by omega)
      ·
        by_cases h20 : q < 4801
        ·
          exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock019 q (by omega)
        ·
          by_cases h21 : q < 5041
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock020 q (by omega)
          ·
            exact checkFloors_sound certificateWeights _ _ _ _ checkInitialBlock021 q (by omega)

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock000 : checkFloors certificateWeights (-7372642916) 5200 5439 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock001 : checkFloors certificateWeights (-7372642916) 5440 5679 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock002 : checkFloors certificateWeights (-7372642916) 5680 5919 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock003 : checkFloors certificateWeights (-7372642916) 5920 6159 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock004 : checkFloors certificateWeights (-7372642916) 6160 6399 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock005 : checkFloors certificateWeights (-7372642916) 6400 6639 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock006 : checkFloors certificateWeights (-7372642916) 6640 6879 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock007 : checkFloors certificateWeights (-7372642916) 6880 7119 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock008 : checkFloors certificateWeights (-7372642916) 7120 7359 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock009 : checkFloors certificateWeights (-7372642916) 7360 7599 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock010 : checkFloors certificateWeights (-7372642916) 7600 7839 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock011 : checkFloors certificateWeights (-7372642916) 7840 8079 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock012 : checkFloors certificateWeights (-7372642916) 8080 8319 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock013 : checkFloors certificateWeights (-7372642916) 8320 8559 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock014 : checkFloors certificateWeights (-7372642916) 8560 8799 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock015 : checkFloors certificateWeights (-7372642916) 8800 9039 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock016 : checkFloors certificateWeights (-7372642916) 9040 9279 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock017 : checkFloors certificateWeights (-7372642916) 9280 9519 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock018 : checkFloors certificateWeights (-7372642916) 9520 9759 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock019 : checkFloors certificateWeights (-7372642916) 9760 9999 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock020 : checkFloors certificateWeights (-7372642916) 10000 10239 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock021 : checkFloors certificateWeights (-7372642916) 10240 10479 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock022 : checkFloors certificateWeights (-7372642916) 10480 10719 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock023 : checkFloors certificateWeights (-7372642916) 10720 10959 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock024 : checkFloors certificateWeights (-7372642916) 10960 11199 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock025 : checkFloors certificateWeights (-7372642916) 11200 11439 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock026 : checkFloors certificateWeights (-7372642916) 11440 11679 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock027 : checkFloors certificateWeights (-7372642916) 11680 11919 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock028 : checkFloors certificateWeights (-7372642916) 11920 12159 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock029 : checkFloors certificateWeights (-7372642916) 12160 12399 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock030 : checkFloors certificateWeights (-7372642916) 12400 12639 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock031 : checkFloors certificateWeights (-7372642916) 12640 12879 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock032 : checkFloors certificateWeights (-7372642916) 12880 13119 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock033 : checkFloors certificateWeights (-7372642916) 13120 13359 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock034 : checkFloors certificateWeights (-7372642916) 13360 13599 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock035 : checkFloors certificateWeights (-7372642916) 13600 13839 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock036 : checkFloors certificateWeights (-7372642916) 13840 14079 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock037 : checkFloors certificateWeights (-7372642916) 14080 14319 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock038 : checkFloors certificateWeights (-7372642916) 14320 14559 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock039 : checkFloors certificateWeights (-7372642916) 14560 14799 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock040 : checkFloors certificateWeights (-7372642916) 14800 15039 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock041 : checkFloors certificateWeights (-7372642916) 15040 15279 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock042 : checkFloors certificateWeights (-7372642916) 15280 15519 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock043 : checkFloors certificateWeights (-7372642916) 15520 15759 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock044 : checkFloors certificateWeights (-7372642916) 15760 15999 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock045 : checkFloors certificateWeights (-7372642916) 16000 16239 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock046 : checkFloors certificateWeights (-7372642916) 16240 16479 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock047 : checkFloors certificateWeights (-7372642916) 16480 16719 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock048 : checkFloors certificateWeights (-7372642916) 16720 16959 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock049 : checkFloors certificateWeights (-7372642916) 16960 17199 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock050 : checkFloors certificateWeights (-7372642916) 17200 17439 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock051 : checkFloors certificateWeights (-7372642916) 17440 17679 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock052 : checkFloors certificateWeights (-7372642916) 17680 17919 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock053 : checkFloors certificateWeights (-7372642916) 17920 18159 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock054 : checkFloors certificateWeights (-7372642916) 18160 18399 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock055 : checkFloors certificateWeights (-7372642916) 18400 18639 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock056 : checkFloors certificateWeights (-7372642916) 18640 18879 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock057 : checkFloors certificateWeights (-7372642916) 18880 19119 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock058 : checkFloors certificateWeights (-7372642916) 19120 19359 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock059 : checkFloors certificateWeights (-7372642916) 19360 19599 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock060 : checkFloors certificateWeights (-7372642916) 19600 19839 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock061 : checkFloors certificateWeights (-7372642916) 19840 20079 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock062 : checkFloors certificateWeights (-7372642916) 20080 20319 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock063 : checkFloors certificateWeights (-7372642916) 20320 20559 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock064 : checkFloors certificateWeights (-7372642916) 20560 20799 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock065 : checkFloors certificateWeights (-7372642916) 20800 21039 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock066 : checkFloors certificateWeights (-7372642916) 21040 21279 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock067 : checkFloors certificateWeights (-7372642916) 21280 21519 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock068 : checkFloors certificateWeights (-7372642916) 21520 21759 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock069 : checkFloors certificateWeights (-7372642916) 21760 21999 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock070 : checkFloors certificateWeights (-7372642916) 22000 22239 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock071 : checkFloors certificateWeights (-7372642916) 22240 22479 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock072 : checkFloors certificateWeights (-7372642916) 22480 22719 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock073 : checkFloors certificateWeights (-7372642916) 22720 22959 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock074 : checkFloors certificateWeights (-7372642916) 22960 23199 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock075 : checkFloors certificateWeights (-7372642916) 23200 23439 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock076 : checkFloors certificateWeights (-7372642916) 23440 23679 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock077 : checkFloors certificateWeights (-7372642916) 23680 23919 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock078 : checkFloors certificateWeights (-7372642916) 23920 24159 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock079 : checkFloors certificateWeights (-7372642916) 24160 24399 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock080 : checkFloors certificateWeights (-7372642916) 24400 24639 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock081 : checkFloors certificateWeights (-7372642916) 24640 24879 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock082 : checkFloors certificateWeights (-7372642916) 24880 25119 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock083 : checkFloors certificateWeights (-7372642916) 25120 25359 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock084 : checkFloors certificateWeights (-7372642916) 25360 25599 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock085 : checkFloors certificateWeights (-7372642916) 25600 25839 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock086 : checkFloors certificateWeights (-7372642916) 25840 26079 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock087 : checkFloors certificateWeights (-7372642916) 26080 26319 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock088 : checkFloors certificateWeights (-7372642916) 26320 26559 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock089 : checkFloors certificateWeights (-7372642916) 26560 26799 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock090 : checkFloors certificateWeights (-7372642916) 26800 27039 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock091 : checkFloors certificateWeights (-7372642916) 27040 27279 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock092 : checkFloors certificateWeights (-7372642916) 27280 27519 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock093 : checkFloors certificateWeights (-7372642916) 27520 27759 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock094 : checkFloors certificateWeights (-7372642916) 27760 27999 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock095 : checkFloors certificateWeights (-7372642916) 28000 28239 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock096 : checkFloors certificateWeights (-7372642916) 28240 28479 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock097 : checkFloors certificateWeights (-7372642916) 28480 28719 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock098 : checkFloors certificateWeights (-7372642916) 28720 28959 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock099 : checkFloors certificateWeights (-7372642916) 28960 29199 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock100 : checkFloors certificateWeights (-7372642916) 29200 29439 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock101 : checkFloors certificateWeights (-7372642916) 29440 29679 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock102 : checkFloors certificateWeights (-7372642916) 29680 29919 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock103 : checkFloors certificateWeights (-7372642916) 29920 30159 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock104 : checkFloors certificateWeights (-7372642916) 30160 30399 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock105 : checkFloors certificateWeights (-7372642916) 30400 30639 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock106 : checkFloors certificateWeights (-7372642916) 30640 30879 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock107 : checkFloors certificateWeights (-7372642916) 30880 31119 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock108 : checkFloors certificateWeights (-7372642916) 31120 31359 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock109 : checkFloors certificateWeights (-7372642916) 31360 31599 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock110 : checkFloors certificateWeights (-7372642916) 31600 31839 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock111 : checkFloors certificateWeights (-7372642916) 31840 32079 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock112 : checkFloors certificateWeights (-7372642916) 32080 32319 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock113 : checkFloors certificateWeights (-7372642916) 32320 32559 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock114 : checkFloors certificateWeights (-7372642916) 32560 32799 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock115 : checkFloors certificateWeights (-7372642916) 32800 33039 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock116 : checkFloors certificateWeights (-7372642916) 33040 33279 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock117 : checkFloors certificateWeights (-7372642916) 33280 33519 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock118 : checkFloors certificateWeights (-7372642916) 33520 33759 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock119 : checkFloors certificateWeights (-7372642916) 33760 33999 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock120 : checkFloors certificateWeights (-7372642916) 34000 34239 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock121 : checkFloors certificateWeights (-7372642916) 34240 34479 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock122 : checkFloors certificateWeights (-7372642916) 34480 34719 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock123 : checkFloors certificateWeights (-7372642916) 34720 34959 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock124 : checkFloors certificateWeights (-7372642916) 34960 35199 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock125 : checkFloors certificateWeights (-7372642916) 35200 35439 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock126 : checkFloors certificateWeights (-7372642916) 35440 35679 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock127 : checkFloors certificateWeights (-7372642916) 35680 35919 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock128 : checkFloors certificateWeights (-7372642916) 35920 36159 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock129 : checkFloors certificateWeights (-7372642916) 36160 36399 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock130 : checkFloors certificateWeights (-7372642916) 36400 36639 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock131 : checkFloors certificateWeights (-7372642916) 36640 36879 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock132 : checkFloors certificateWeights (-7372642916) 36880 37119 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock133 : checkFloors certificateWeights (-7372642916) 37120 37359 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock134 : checkFloors certificateWeights (-7372642916) 37360 37599 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock135 : checkFloors certificateWeights (-7372642916) 37600 37839 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock136 : checkFloors certificateWeights (-7372642916) 37840 38079 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock137 : checkFloors certificateWeights (-7372642916) 38080 38319 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock138 : checkFloors certificateWeights (-7372642916) 38320 38559 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock139 : checkFloors certificateWeights (-7372642916) 38560 38799 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock140 : checkFloors certificateWeights (-7372642916) 38800 39039 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock141 : checkFloors certificateWeights (-7372642916) 39040 39279 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock142 : checkFloors certificateWeights (-7372642916) 39280 39519 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock143 : checkFloors certificateWeights (-7372642916) 39520 39759 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock144 : checkFloors certificateWeights (-7372642916) 39760 39999 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock145 : checkFloors certificateWeights (-7372642916) 40000 40239 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock146 : checkFloors certificateWeights (-7372642916) 40240 40479 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock147 : checkFloors certificateWeights (-7372642916) 40480 40719 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock148 : checkFloors certificateWeights (-7372642916) 40720 40959 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock149 : checkFloors certificateWeights (-7372642916) 40960 41199 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock150 : checkFloors certificateWeights (-7372642916) 41200 41439 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock151 : checkFloors certificateWeights (-7372642916) 41440 41679 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock152 : checkFloors certificateWeights (-7372642916) 41680 41919 8 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checkMiddleBlock153 : checkFloors certificateWeights (-7372642916) 41920 41999 7 = true := rfl

private theorem checkMiddle (q : ℕ) (hl : 5200 ≤ q) (hu : q < 42000) :
    (-7372642916) ≤ floorValue certificateWeights q := by
  by_cases h77 : q < 23680
  ·
    by_cases h38 : q < 14320
    ·
      by_cases h19 : q < 9760
      ·
        by_cases h9 : q < 7360
        ·
          by_cases h4 : q < 6160
          ·
            by_cases h2 : q < 5680
            ·
              by_cases h1 : q < 5440
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock000 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock001 q (by omega)
            ·
              by_cases h3 : q < 5920
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock002 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock003 q (by omega)
          ·
            by_cases h6 : q < 6640
            ·
              by_cases h5 : q < 6400
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock004 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock005 q (by omega)
            ·
              by_cases h7 : q < 6880
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock006 q (by omega)
              ·
                by_cases h8 : q < 7120
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock007 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock008 q (by omega)
        ·
          by_cases h14 : q < 8560
          ·
            by_cases h11 : q < 7840
            ·
              by_cases h10 : q < 7600
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock009 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock010 q (by omega)
            ·
              by_cases h12 : q < 8080
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock011 q (by omega)
              ·
                by_cases h13 : q < 8320
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock012 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock013 q (by omega)
          ·
            by_cases h16 : q < 9040
            ·
              by_cases h15 : q < 8800
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock014 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock015 q (by omega)
            ·
              by_cases h17 : q < 9280
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock016 q (by omega)
              ·
                by_cases h18 : q < 9520
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock017 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock018 q (by omega)
      ·
        by_cases h28 : q < 11920
        ·
          by_cases h23 : q < 10720
          ·
            by_cases h21 : q < 10240
            ·
              by_cases h20 : q < 10000
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock019 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock020 q (by omega)
            ·
              by_cases h22 : q < 10480
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock021 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock022 q (by omega)
          ·
            by_cases h25 : q < 11200
            ·
              by_cases h24 : q < 10960
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock023 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock024 q (by omega)
            ·
              by_cases h26 : q < 11440
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock025 q (by omega)
              ·
                by_cases h27 : q < 11680
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock026 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock027 q (by omega)
        ·
          by_cases h33 : q < 13120
          ·
            by_cases h30 : q < 12400
            ·
              by_cases h29 : q < 12160
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock028 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock029 q (by omega)
            ·
              by_cases h31 : q < 12640
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock030 q (by omega)
              ·
                by_cases h32 : q < 12880
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock031 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock032 q (by omega)
          ·
            by_cases h35 : q < 13600
            ·
              by_cases h34 : q < 13360
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock033 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock034 q (by omega)
            ·
              by_cases h36 : q < 13840
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock035 q (by omega)
              ·
                by_cases h37 : q < 14080
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock036 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock037 q (by omega)
    ·
      by_cases h57 : q < 18880
      ·
        by_cases h47 : q < 16480
        ·
          by_cases h42 : q < 15280
          ·
            by_cases h40 : q < 14800
            ·
              by_cases h39 : q < 14560
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock038 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock039 q (by omega)
            ·
              by_cases h41 : q < 15040
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock040 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock041 q (by omega)
          ·
            by_cases h44 : q < 15760
            ·
              by_cases h43 : q < 15520
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock042 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock043 q (by omega)
            ·
              by_cases h45 : q < 16000
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock044 q (by omega)
              ·
                by_cases h46 : q < 16240
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock045 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock046 q (by omega)
        ·
          by_cases h52 : q < 17680
          ·
            by_cases h49 : q < 16960
            ·
              by_cases h48 : q < 16720
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock047 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock048 q (by omega)
            ·
              by_cases h50 : q < 17200
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock049 q (by omega)
              ·
                by_cases h51 : q < 17440
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock050 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock051 q (by omega)
          ·
            by_cases h54 : q < 18160
            ·
              by_cases h53 : q < 17920
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock052 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock053 q (by omega)
            ·
              by_cases h55 : q < 18400
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock054 q (by omega)
              ·
                by_cases h56 : q < 18640
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock055 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock056 q (by omega)
      ·
        by_cases h67 : q < 21280
        ·
          by_cases h62 : q < 20080
          ·
            by_cases h59 : q < 19360
            ·
              by_cases h58 : q < 19120
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock057 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock058 q (by omega)
            ·
              by_cases h60 : q < 19600
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock059 q (by omega)
              ·
                by_cases h61 : q < 19840
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock060 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock061 q (by omega)
          ·
            by_cases h64 : q < 20560
            ·
              by_cases h63 : q < 20320
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock062 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock063 q (by omega)
            ·
              by_cases h65 : q < 20800
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock064 q (by omega)
              ·
                by_cases h66 : q < 21040
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock065 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock066 q (by omega)
        ·
          by_cases h72 : q < 22480
          ·
            by_cases h69 : q < 21760
            ·
              by_cases h68 : q < 21520
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock067 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock068 q (by omega)
            ·
              by_cases h70 : q < 22000
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock069 q (by omega)
              ·
                by_cases h71 : q < 22240
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock070 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock071 q (by omega)
          ·
            by_cases h74 : q < 22960
            ·
              by_cases h73 : q < 22720
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock072 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock073 q (by omega)
            ·
              by_cases h75 : q < 23200
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock074 q (by omega)
              ·
                by_cases h76 : q < 23440
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock075 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock076 q (by omega)
  ·
    by_cases h115 : q < 32800
    ·
      by_cases h96 : q < 28240
      ·
        by_cases h86 : q < 25840
        ·
          by_cases h81 : q < 24640
          ·
            by_cases h79 : q < 24160
            ·
              by_cases h78 : q < 23920
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock077 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock078 q (by omega)
            ·
              by_cases h80 : q < 24400
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock079 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock080 q (by omega)
          ·
            by_cases h83 : q < 25120
            ·
              by_cases h82 : q < 24880
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock081 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock082 q (by omega)
            ·
              by_cases h84 : q < 25360
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock083 q (by omega)
              ·
                by_cases h85 : q < 25600
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock084 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock085 q (by omega)
        ·
          by_cases h91 : q < 27040
          ·
            by_cases h88 : q < 26320
            ·
              by_cases h87 : q < 26080
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock086 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock087 q (by omega)
            ·
              by_cases h89 : q < 26560
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock088 q (by omega)
              ·
                by_cases h90 : q < 26800
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock089 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock090 q (by omega)
          ·
            by_cases h93 : q < 27520
            ·
              by_cases h92 : q < 27280
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock091 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock092 q (by omega)
            ·
              by_cases h94 : q < 27760
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock093 q (by omega)
              ·
                by_cases h95 : q < 28000
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock094 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock095 q (by omega)
      ·
        by_cases h105 : q < 30400
        ·
          by_cases h100 : q < 29200
          ·
            by_cases h98 : q < 28720
            ·
              by_cases h97 : q < 28480
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock096 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock097 q (by omega)
            ·
              by_cases h99 : q < 28960
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock098 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock099 q (by omega)
          ·
            by_cases h102 : q < 29680
            ·
              by_cases h101 : q < 29440
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock100 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock101 q (by omega)
            ·
              by_cases h103 : q < 29920
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock102 q (by omega)
              ·
                by_cases h104 : q < 30160
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock103 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock104 q (by omega)
        ·
          by_cases h110 : q < 31600
          ·
            by_cases h107 : q < 30880
            ·
              by_cases h106 : q < 30640
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock105 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock106 q (by omega)
            ·
              by_cases h108 : q < 31120
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock107 q (by omega)
              ·
                by_cases h109 : q < 31360
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock108 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock109 q (by omega)
          ·
            by_cases h112 : q < 32080
            ·
              by_cases h111 : q < 31840
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock110 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock111 q (by omega)
            ·
              by_cases h113 : q < 32320
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock112 q (by omega)
              ·
                by_cases h114 : q < 32560
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock113 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock114 q (by omega)
    ·
      by_cases h134 : q < 37360
      ·
        by_cases h124 : q < 34960
        ·
          by_cases h119 : q < 33760
          ·
            by_cases h117 : q < 33280
            ·
              by_cases h116 : q < 33040
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock115 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock116 q (by omega)
            ·
              by_cases h118 : q < 33520
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock117 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock118 q (by omega)
          ·
            by_cases h121 : q < 34240
            ·
              by_cases h120 : q < 34000
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock119 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock120 q (by omega)
            ·
              by_cases h122 : q < 34480
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock121 q (by omega)
              ·
                by_cases h123 : q < 34720
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock122 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock123 q (by omega)
        ·
          by_cases h129 : q < 36160
          ·
            by_cases h126 : q < 35440
            ·
              by_cases h125 : q < 35200
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock124 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock125 q (by omega)
            ·
              by_cases h127 : q < 35680
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock126 q (by omega)
              ·
                by_cases h128 : q < 35920
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock127 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock128 q (by omega)
          ·
            by_cases h131 : q < 36640
            ·
              by_cases h130 : q < 36400
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock129 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock130 q (by omega)
            ·
              by_cases h132 : q < 36880
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock131 q (by omega)
              ·
                by_cases h133 : q < 37120
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock132 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock133 q (by omega)
      ·
        by_cases h144 : q < 39760
        ·
          by_cases h139 : q < 38560
          ·
            by_cases h136 : q < 37840
            ·
              by_cases h135 : q < 37600
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock134 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock135 q (by omega)
            ·
              by_cases h137 : q < 38080
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock136 q (by omega)
              ·
                by_cases h138 : q < 38320
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock137 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock138 q (by omega)
          ·
            by_cases h141 : q < 39040
            ·
              by_cases h140 : q < 38800
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock139 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock140 q (by omega)
            ·
              by_cases h142 : q < 39280
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock141 q (by omega)
              ·
                by_cases h143 : q < 39520
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock142 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock143 q (by omega)
        ·
          by_cases h149 : q < 40960
          ·
            by_cases h146 : q < 40240
            ·
              by_cases h145 : q < 40000
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock144 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock145 q (by omega)
            ·
              by_cases h147 : q < 40480
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock146 q (by omega)
              ·
                by_cases h148 : q < 40720
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock147 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock148 q (by omega)
          ·
            by_cases h151 : q < 41440
            ·
              by_cases h150 : q < 41200
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock149 q (by omega)
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock150 q (by omega)
            ·
              by_cases h152 : q < 41680
              ·
                exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock151 q (by omega)
              ·
                by_cases h153 : q < 41920
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock152 q (by omega)
                ·
                  exact checkFloors_sound certificateWeights _ _ _ _ checkMiddleBlock153 q (by omega)

private theorem elementary_psi_tail (n : ℕ) (hn : 3594642 ≤ n) :
    Chebyshev.psi (n : ℝ) ≤ (41 / 40 : ℝ) * n := by
  apply psi_le_of_certificate certificateWeights (K := 5200) (T := 42000) (n := n)
    (D := 8589934592) (M := 7372642916) (B := 469475895465) (A := 989563308789) (S := 8739723466)
    hn (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) weights_supported
    weights_balanced
  · intro q hl hu
    exact_mod_cast checkInitial q hl hu
  · intro q hl hu
    exact_mod_cast checkMiddle q hl hu
  · rw [weights_mass]
    norm_num
  · rw [weights_abs]
  · exact weights_slope
  · norm_num

theorem dusart_theta_tail_ok : FactoringJacobsthalDag.Specs.DusartThetaTailSpec := by
  constructor
  · intro n hn
    rw [← theta_eq_locked]
    exact (Chebyshev.theta_le_psi _).trans (elementary_psi_tail n (by omega))
  · intro _
    exact ⟨4, by norm_num, prime_factor_log_bound⟩

#print axioms dusart_theta_tail_ok

end FactoringJacobsthalDag.DusartThetaTail
