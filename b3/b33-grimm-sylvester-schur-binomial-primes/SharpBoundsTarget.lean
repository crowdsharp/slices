module
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic.NormNum.Prime
@[expose] public section
open Classical
set_option Elab.async false

namespace SharpBounds

/- Airtight Mathlib-bound spec: Sylvester-Schur theorem threshold `k₀`.
    For every `k ≥ k₀` and every `n ≥ k`, the product `∏_{j=1}^k (n + j)` has a prime divisor `p > k`
    (exact threshold `k₀ = 1`, proved by Sylvester 1892 / Schur 1929 / Erdős 1934). -/
def B21SylvesterSchurExactBound (k0 : ℝ) : Prop :=
  ∀ k n : ℕ, k0 ≤ (k : ℝ) → 1 ≤ k → k ≤ n →
    ∃ p : ℕ, Nat.Prime p ∧ k < p ∧ p ∣ (∏ j ∈ Finset.Icc 1 k, (n + j))

end SharpBounds
/- Sylvester-Schur donor: AllenGrahamHart/FormalConjectures-Bench, commit 482dacc4d9335240f26218cdc62032da3100392b. Adapted to Mathlib 4.36 and the CrowdSharp product. -/
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
namespace Erdos699Formalization

/-
The interval form of Sylvester-Schur: every block of `k` consecutive integers
strictly above `k` contains an integer divisible by a prime greater than `k`.
-/
/-
A sufficient binomial-coefficient inequality for Sylvester-Schur, in the
notation of the interval `[m, m + k)`.  This is Granville's Proposition 5.10.1
criterion with `N = m + k - 1` and `π(k)` represented as
`(k + 1).primesBelow.card`.
-/
/-
For each interval length `k`, a threshold `m₀` where Granville's binomial
inequality holds, together with direct interval checks below that threshold.
The monotonicity lemma below propagates the threshold case to all larger
starts, where the binomial criterion supplies the interval witness.
-/
/-
The remaining bounded part after the explicit large-start criterion below:
for `k > 1`, it is enough to handle starts up to `k! * 2^(k-1)`.
-/
section RealInequalities

open Real

private theorem scaledLogConcave (b : ℝ) (hb : 0 ≤ b) :
    ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ =>
      log x + √(((5 : ℝ) / 2) * x) * log (((5 : ℝ) / 2) * x) - b * x) := by
  let g : ℝ →ₗ[ℝ] ℝ := ((5 : ℝ) / 2) • LinearMap.id
  have hs : Set.Ioi (0.5 : ℝ) ⊆ g ⁻¹' Set.Ioi 1 := by
    intro x hx
    change 0.5 < x at hx
    change 1 < (5 : ℝ) / 2 * x
    linarith only [hx]
  have hroot := (strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap g).subset hs (convex_Ioi _)
  have hlog := strictConcaveOn_log_Ioi.concaveOn.subset
    (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 0.5)) (convex_Ioi _)
  have hlin := (convexOn_id (𝕜 := ℝ) (convex_Ioi (0.5 : ℝ))).smul hb
  exact (hlog.add hroot).sub hlin

set_option exponentiation.threshold 5000 in
set_option maxRecDepth 4000 in
theorem real_central_gap_five_halves {x : ℝ} (hx_large : (4410 : ℝ) ≤ x) :
    x * (((5 : ℝ) / 2 * x) ^ √(((5 : ℝ) / 2 * x))) *
        4 ^ (((5 : ℝ) / 2 * x) / 3) < 4 ^ x := by
  let f : ℝ → ℝ :=
    fun x => log x + √(((5 : ℝ) / 2 * x)) * log (((5 : ℝ) / 2 * x)) -
      log 4 / 6 * x
  have hf_pos :
      ∀ x, 0 < x →
        0 < x * (((5 : ℝ) / 2 * x) ^ √(((5 : ℝ) / 2 * x))) / 4 ^ (x / 6) := by
    intro x hx
    have hbase : 0 < (5 : ℝ) / 2 * x := mul_pos (by norm_num) hx
    exact div_pos (mul_pos hx (rpow_pos_of_pos hbase _)) (rpow_pos_of_pos four_pos _)
  have hf :
      ∀ x, 0 < x →
        f x =
          log (x * (((5 : ℝ) / 2 * x) ^ √(((5 : ℝ) / 2 * x))) / 4 ^ (x / 6)) := by
    intro x hx
    have hbase : 0 < (5 : ℝ) / 2 * x := mul_pos (by norm_num) hx
    have hrpow : 0 < ((5 : ℝ) / 2 * x) ^ √(((5 : ℝ) / 2 * x)) :=
      rpow_pos_of_pos hbase _
    rw [log_div (mul_pos hx hrpow).ne' (rpow_pos_of_pos four_pos _).ne',
      log_mul hx.ne' hrpow.ne', log_rpow hbase, log_rpow zero_lt_four]
    ring
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_large
  rw [← div_lt_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div,
    ← rpow_sub four_pos, show x - (5 / 2 * x) / 3 = x / 6 by ring,
    ← log_neg_iff (hf_pos x hx_pos), ← hf x hx_pos]
  · have hconcave : ConcaveOn ℝ (Set.Ioi 0.5) f := scaledLogConcave _ (div_nonneg (log_nonneg (by norm_num)) (by norm_num))
    have hleft : 0.5 < (3240 : ℝ) := by norm_num
    have hx_mem : x ∈ Set.Ioi (0.5 : ℝ) := by change (0.5 : ℝ) < x; linarith
    have hleft_lt_right : (3240 : ℝ) < 4410 := by norm_num
    have hright_le_x : (4410 : ℝ) ≤ x := hx_large
    have hfleft : 0 ≤ f 3240 := by
      have hsqrt : √(((5 : ℝ) / 2 * 3240)) = 90 := by
        rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
        norm_num
      rw [hf _ (by norm_num), log_nonneg_iff (hf_pos _ (by norm_num)), hsqrt,
        one_le_div (by positivity)]
      rw [show (((5 : ℝ) / 2 * 3240) : ℝ) = 8100 by norm_num,
        show (90 : ℝ) = (90 : ℕ) by norm_num,
        show (3240 / 6 : ℝ) = (540 : ℕ) by norm_num]
      rw [Real.rpow_natCast, Real.rpow_natCast]
      norm_num1
    have hfright : f 4410 < 0 := by
      have hsqrt : √(((5 : ℝ) / 2 * 4410)) = 105 := by
        rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
        norm_num
      rw [hf _ (by norm_num), log_neg_iff (hf_pos _ (by norm_num)), hsqrt,
        div_lt_one (by positivity)]
      rw [show (((5 : ℝ) / 2 * 4410) : ℝ) = 11025 by norm_num,
        show (105 : ℝ) = (105 : ℕ) by norm_num,
        show (4410 / 6 : ℝ) = (735 : ℕ) by norm_num]
      rw [Real.rpow_natCast, Real.rpow_natCast]
      norm_num1
    have hright_le_left : f 4410 ≤ f 3240 := le_trans (le_of_lt hfright) hfleft
    exact lt_of_le_of_lt
      (hconcave.right_le_of_le_left'' hleft hx_mem hleft_lt_right hright_le_x
        hright_le_left)
      hfright

set_option exponentiation.threshold 5000 in
set_option maxRecDepth 4000 in
theorem real_scaled_power_boundary_five_halves {x : ℝ} (hx_large : (4840 : ℝ) ≤ x) :
    x * (((5 : ℝ) / 2 * x) ^ √(((5 : ℝ) / 2 * x))) < ((5 : ℝ) / 4) ^ x := by
  let f : ℝ → ℝ :=
    fun x => log x + √(((5 : ℝ) / 2 * x)) * log (((5 : ℝ) / 2 * x)) -
      log ((5 : ℝ) / 4) * x
  have hf_pos :
      ∀ x, 0 < x →
        0 < x * (((5 : ℝ) / 2 * x) ^ √(((5 : ℝ) / 2 * x))) /
          ((5 : ℝ) / 4) ^ x := by
    intro x hx
    have hbase : 0 < (5 : ℝ) / 2 * x := mul_pos (by norm_num) hx
    exact div_pos (mul_pos hx (rpow_pos_of_pos hbase _)) (rpow_pos_of_pos (by norm_num) _)
  have hf :
      ∀ x, 0 < x →
        f x =
          log (x * (((5 : ℝ) / 2 * x) ^ √(((5 : ℝ) / 2 * x))) /
            ((5 : ℝ) / 4) ^ x) := by
    intro x hx
    have hbase : 0 < (5 : ℝ) / 2 * x := mul_pos (by norm_num) hx
    have hrpow : 0 < ((5 : ℝ) / 2 * x) ^ √(((5 : ℝ) / 2 * x)) :=
      rpow_pos_of_pos hbase _
    rw [log_div (mul_pos hx hrpow).ne' (rpow_pos_of_pos (by norm_num) _).ne',
      log_mul hx.ne' hrpow.ne', log_rpow hbase, log_rpow (by norm_num : (0 : ℝ) < 5 / 4)]
    ring
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_large
  rw [← div_lt_one (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 4) x),
    ← log_neg_iff (hf_pos x hx_pos), ← hf x hx_pos]
  · have hconcave : ConcaveOn ℝ (Set.Ioi 0.5) f := scaledLogConcave _ (log_nonneg (by norm_num))
    have hleft : 0.5 < (4410 : ℝ) := by norm_num
    have hx_mem : x ∈ Set.Ioi (0.5 : ℝ) := by change (0.5 : ℝ) < x; linarith
    have hleft_lt_right : (4410 : ℝ) < 4840 := by norm_num
    have hright_le_x : (4840 : ℝ) ≤ x := hx_large
    have hfleft : 0 ≤ f 4410 := by
      have hsqrt : √(((5 : ℝ) / 2 * 4410)) = 105 := by
        rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
        norm_num
      rw [hf _ (by norm_num), log_nonneg_iff (hf_pos _ (by norm_num)), hsqrt,
        one_le_div (by positivity)]
      rw [show (((5 : ℝ) / 2 * 4410) : ℝ) = 11025 by norm_num,
        show (105 : ℝ) = (105 : ℕ) by norm_num,
        show (4410 : ℝ) = (4410 : ℕ) by norm_num]
      rw [Real.rpow_natCast, Real.rpow_natCast, div_pow]
      rw [div_le_iff₀ (by positivity)]
      norm_num1
    have hfright : f 4840 < 0 := by
      have hsqrt : √(((5 : ℝ) / 2 * 4840)) = 110 := by
        rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
        norm_num
      rw [hf _ (by norm_num), log_neg_iff (hf_pos _ (by norm_num)), hsqrt,
        div_lt_one (by positivity)]
      rw [show (((5 : ℝ) / 2 * 4840) : ℝ) = 12100 by norm_num,
        show (110 : ℝ) = (110 : ℕ) by norm_num,
        show (4840 : ℝ) = (4840 : ℕ) by norm_num]
      rw [Real.rpow_natCast, Real.rpow_natCast, div_pow]
      rw [lt_div_iff₀ (by positivity)]
      norm_num1
    have hright_le_left : f 4840 ≤ f 4410 := le_trans (le_of_lt hfright) hfleft
    exact lt_of_le_of_lt
      (hconcave.right_le_of_le_left'' hleft hx_mem hleft_lt_right hright_le_x
        hright_le_left)
      hfright

noncomputable def scaledPowerLog (x y : ℝ) : ℝ :=
  log x + √y * log y - x * log (y / (2 * x))

lemma hasDerivAt_scaledPowerLog {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun y => scaledPowerLog x y)
      (((2 + log y) / (2 * √y)) - x / y) y := by
  have hne2x : 2 * x ≠ 0 := by positivity
  have hlog : HasDerivAt (fun t : ℝ => log t) (1 / y) y := by
    simpa [one_div] using hasDerivAt_log hy.ne'
  have hsqrt : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √y)) y :=
    hasDerivAt_sqrt hy.ne'
  have hprod :
      HasDerivAt (fun t : ℝ => √t * log t)
        (√y * (1 / y) + (1 / (2 * √y)) * log y) y :=
    by simpa [Pi.mul_def, mul_comm, add_comm, add_left_comm] using hsqrt.mul hlog
  have hdiv :
      HasDerivAt (fun t : ℝ => t / (2 * x)) (1 / (2 * x)) y := by
    simpa using (hasDerivAt_id y).div_const (2 * x)
  have hlogdiv :
      HasDerivAt (fun t : ℝ => log (t / (2 * x))) (1 / y) y := by
    have hydiv : y / (2 * x) ≠ 0 := by positivity
    have hcomp := (hasDerivAt_log hydiv).comp y hdiv
    convert! hcomp using 1
    field_simp [hy.ne', hne2x]
  have hmain :
      HasDerivAt (fun t : ℝ => log x + √t * log t - x * log (t / (2 * x)))
        ((√y * (1 / y) + (1 / (2 * √y)) * log y) - x * (1 / y)) y :=
    by
      have hmain0 := ((hasDerivAt_const y (log x)).add hprod).sub
        ((hasDerivAt_const y x).mul hlogdiv)
      convert! hmain0 using 1
      ring
  convert! hmain using 1
  · field_simp [sqrt_sq_eq_abs, abs_of_pos (sqrt_pos_of_pos hy)]
    rw [sq_sqrt hy.le]
    ring

lemma deriv_scaledPowerLog_nonpos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hmain : √y * (2 + log y) ≤ 2 * x) :
    deriv (fun t => scaledPowerLog x t) y ≤ 0 := by
  have hderiv := (hasDerivAt_scaledPowerLog (x := x) (y := y) hx hy).deriv
  rw [hderiv]
  have hsqrt_pos : 0 < √y := sqrt_pos_of_pos hy
  rw [sub_nonpos]
  rw [div_le_div_iff₀ (mul_pos two_pos hsqrt_pos) hy]
  nlinarith [sq_sqrt hy.le]

lemma scaledPowerLog_eq_log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    scaledPowerLog x y = log (x * y ^ √y / (y / (2 * x)) ^ x) := by
  unfold scaledPowerLog
  rw [log_div (mul_pos hx (rpow_pos_of_pos hy _)).ne'
      (rpow_pos_of_pos (div_pos hy (mul_pos two_pos hx)) _).ne',
    log_mul hx.ne' (rpow_pos_of_pos hy _).ne',
    log_rpow hy, log_rpow (div_pos hy (mul_pos two_pos hx))]

theorem real_scaled_power_of_deriv_bound {x y : ℝ} (hx_large : (4840 : ℝ) ≤ x)
    (hy_lower : (5 : ℝ) / 2 * x ≤ y)
    (hderiv : ∀ z ∈ Set.Icc (((5 : ℝ) / 2) * x) y, √z * (2 + log z) ≤ 2 * x) :
    x * y ^ √y < (y / (2 * x)) ^ x := by
  let a : ℝ := (5 : ℝ) / 2 * x
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx_large
  have ha : 0 < a := by dsimp [a]; positivity
  have hy : 0 < y := lt_of_lt_of_le ha (by simpa [a] using hy_lower)
  have hcont : ContinuousOn (fun t => scaledPowerLog x t) (Set.Icc a y) := by
    unfold scaledPowerLog
    have hid : ContinuousOn (fun t : ℝ => t) (Set.Icc a y) := continuous_id.continuousOn
    have hlogt : ContinuousOn (fun t : ℝ => log t) (Set.Icc a y) :=
      hid.log (fun t ht => by nlinarith [ha, ht.1])
    have hdiv : ContinuousOn (fun t : ℝ => t / (2 * x)) (Set.Icc a y) := by
      exact hid.div continuous_const.continuousOn (fun _ _ => by positivity)
    have hlogdiv : ContinuousOn (fun t : ℝ => log (t / (2 * x))) (Set.Icc a y) :=
      hdiv.log (fun t ht => by
        have htpos : 0 < t := by nlinarith [ha, ht.1]
        exact (div_pos htpos (mul_pos two_pos hx)).ne')
    exact (continuous_const.continuousOn.add (hid.sqrt.mul hlogt)).sub
      (continuous_const.continuousOn.mul hlogdiv)
  have hdiff : DifferentiableOn ℝ (fun t => scaledPowerLog x t) (interior (Set.Icc a y)) := by
    intro z hz
    have hzIcc : z ∈ Set.Icc a y := interior_subset hz
    have hzpos : 0 < z := by nlinarith [ha, hzIcc.1]
    exact (hasDerivAt_scaledPowerLog hx hzpos).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ z ∈ interior (Set.Icc a y), deriv (fun t => scaledPowerLog x t) z ≤ 0 := by
    intro z hz
    have hzIcc : z ∈ Set.Icc a y := interior_subset hz
    have hzpos : 0 < z := by nlinarith [ha, hzIcc.1]
    exact deriv_scaledPowerLog_nonpos hx hzpos (hderiv z hzIcc)
  have hanti : AntitoneOn (fun t => scaledPowerLog x t) (Set.Icc a y) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a y) hcont hdiff hnonpos
  have ha_mem : a ∈ Set.Icc a y := ⟨le_rfl, by simpa [a] using hy_lower⟩
  have hy_mem : y ∈ Set.Icc a y := ⟨by simpa [a] using hy_lower, le_rfl⟩
  have hlog_le : scaledPowerLog x y ≤ scaledPowerLog x a :=
    hanti ha_mem hy_mem (by simpa [a] using hy_lower)
  have hboundary : scaledPowerLog x a < 0 := by
    have hb := real_scaled_power_boundary_five_halves (x := x) hx_large
    have hratio_pos : 0 < x * a ^ √a / (a / (2 * x)) ^ x := by positivity
    rw [scaledPowerLog_eq_log_ratio hx ha, log_neg_iff hratio_pos]
    have ha_eq : a / (2 * x) = (5 : ℝ) / 4 := by
      dsimp [a]
      field_simp [(ne_of_gt hx)]
      ring
    rw [ha_eq, div_lt_one (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 4) x)]
    simpa [a] using hb
  have hlog_neg : scaledPowerLog x y < 0 := lt_of_le_of_lt hlog_le hboundary
  have hratio_pos : 0 < x * y ^ √y / (y / (2 * x)) ^ x := by positivity
  rw [scaledPowerLog_eq_log_ratio hx hy, log_neg_iff hratio_pos] at hlog_neg
  rwa [div_lt_one (rpow_pos_of_pos (div_pos hy (mul_pos two_pos hx)) x)] at hlog_neg

theorem real_deriv_bound_four_thirds {x y : ℝ} (hx_large : (4840 : ℝ) ≤ x)
    (hy_pos : 0 < y) (hy_cube : y ^ (3 : ℕ) ≤ x ^ (4 : ℕ)) :
    √y * (2 + log y) ≤ 2 * x := by
  have hx_nonneg : 0 ≤ x := by linarith
  have hy_nonneg : 0 ≤ y := hy_pos.le
  have hlog : log y ≤ y ^ ((1 : ℝ) / 10) / ((1 : ℝ) / 10) :=
    log_le_rpow_div hy_nonneg (by norm_num)
  have hlog' : log y ≤ 10 * y ^ ((1 : ℝ) / 10) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hlog
  have hy_sqrt_le : √y ≤ x ^ ((2 : ℝ) / 3) := by
    rw [sqrt_eq_rpow]
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ y ^ (3 : ℕ)) hy_cube
      (by norm_num : 0 ≤ (1 : ℝ) / 6)
    rw [← Real.rpow_natCast y 3, ← Real.rpow_natCast x 4] at h
    rw [← Real.rpow_mul hy_nonneg, ← Real.rpow_mul hx_nonneg] at h
    norm_num at h
    exact h
  have hy_three_fifths_le : y ^ ((3 : ℝ) / 5) ≤ x ^ ((4 : ℝ) / 5) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ y ^ (3 : ℕ)) hy_cube
      (by norm_num : 0 ≤ (1 : ℝ) / 5)
    rw [← Real.rpow_natCast y 3, ← Real.rpow_natCast x 4] at h
    rw [← Real.rpow_mul hy_nonneg, ← Real.rpow_mul hx_nonneg] at h
    norm_num at h
    exact h
  have hmain_terms : 2 * x ^ ((2 : ℝ) / 3) + 10 * x ^ ((4 : ℝ) / 5) ≤ 2 * x := by
    let t : ℝ := x ^ ((1 : ℝ) / 15)
    have ht_lower : (44 : ℝ) / 25 ≤ t := by
      dsimp [t]
      rw [show (1 : ℝ) / 15 = (15 : ℝ)⁻¹ by norm_num]
      rw [Real.le_rpow_inv_iff_of_pos (by norm_num : 0 ≤ (44 : ℝ) / 25) hx_nonneg
        (by norm_num : 0 < (15 : ℝ))]
      norm_num
      nlinarith
    have hx23 : x ^ ((2 : ℝ) / 3) = t ^ (10 : ℕ) := by
      dsimp [t]
      calc
        x ^ ((2 : ℝ) / 3) = x ^ ((1 : ℝ) / 15 * (10 : ℝ)) := by norm_num
        _ = (x ^ ((1 : ℝ) / 15)) ^ (10 : ℝ) := Real.rpow_mul hx_nonneg _ _
        _ = (x ^ ((1 : ℝ) / 15)) ^ (10 : ℕ) := Real.rpow_natCast _ _
    have hx45 : x ^ ((4 : ℝ) / 5) = t ^ (12 : ℕ) := by
      dsimp [t]
      calc
        x ^ ((4 : ℝ) / 5) = x ^ ((1 : ℝ) / 15 * (12 : ℝ)) := by norm_num
        _ = (x ^ ((1 : ℝ) / 15)) ^ (12 : ℝ) := Real.rpow_mul hx_nonneg _ _
        _ = (x ^ ((1 : ℝ) / 15)) ^ (12 : ℕ) := Real.rpow_natCast _ _
    have hx1 : x = t ^ (15 : ℕ) := by
      dsimp [t]
      calc
        x = x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) / 15 * (15 : ℝ)) := by norm_num
        _ = (x ^ ((1 : ℝ) / 15)) ^ (15 : ℝ) := Real.rpow_mul hx_nonneg _ _
        _ = (x ^ ((1 : ℝ) / 15)) ^ (15 : ℕ) := Real.rpow_natCast _ _
    rw [hx23, hx45, hx1]
    have htpoly : 0 ≤ 2 * t ^ 5 - 10 * t ^ 2 - 2 := by
      have ht2 : ((44 : ℝ) / 25) ^ 2 ≤ t ^ 2 := by
        nlinarith [sq_nonneg (t - (44 : ℝ) / 25)]
      have ht3 : ((44 : ℝ) / 25) ^ 3 ≤ t ^ 3 := by
        nlinarith [sq_nonneg (t - (44 : ℝ) / 25),
          mul_nonneg (sub_nonneg.mpr ht_lower) (sq_nonneg (t + (44 : ℝ) / 25))]
      nlinarith
    have ht10 : 0 ≤ t ^ 10 := by positivity
    nlinarith [mul_nonneg ht10 htpoly]
  calc
    √y * (2 + log y) ≤ √y * (2 + 10 * y ^ ((1 : ℝ) / 10)) := by gcongr
    _ = 2 * √y + 10 * y ^ ((3 : ℝ) / 5) := by
      rw [sqrt_eq_rpow]
      calc
        y ^ ((1 : ℝ) / 2) * (2 + 10 * y ^ ((1 : ℝ) / 10))
            = 2 * y ^ ((1 : ℝ) / 2) +
                10 * (y ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 10)) := by ring
        _ = 2 * y ^ ((1 : ℝ) / 2) + 10 * y ^ ((3 : ℝ) / 5) := by
          rw [← Real.rpow_add hy_pos]
          norm_num
    _ ≤ 2 * x ^ ((2 : ℝ) / 3) + 10 * x ^ ((4 : ℝ) / 5) := by gcongr
    _ ≤ 2 * x := hmain_terms

end RealInequalities

lemma sylvester_schur_interval_one {m : ℕ} (hm : 1 < m) :
    ∃ j p : ℕ, j ∈ Set.Ico m (m + 1) ∧ p.Prime ∧ 1 < p ∧ p ∣ j := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  exact ⟨m, p, by simp, hp, hp.one_lt, hpm⟩

lemma dvd_ascFactorial_of_mem {m k j : ℕ} (hlo : m ≤ j) (hhi : j < m + k) :
    j ∣ m.ascFactorial k := by
  induction k with
  | zero =>
      omega
  | succ k ih =>
      rw [Nat.ascFactorial_succ]
      by_cases hj : j = m + k
      · subst hj
        exact dvd_mul_right _ _
      · have hhi' : j < m + k := by omega
        exact dvd_mul_of_dvd_right (ih hhi') _

lemma prime_not_dvd_factorial_of_lt {p i : ℕ} (hp : p.Prime) (hpi : i < p) :
    ¬ p ∣ i.factorial := by
  rw [hp.dvd_factorial]
  exact not_le_of_gt hpi

lemma exists_mem_Ico_dvd_of_prime_dvd_ascFactorial {m k p : ℕ}
    (hp : p.Prime) (h : p ∣ m.ascFactorial k) :
    ∃ j : ℕ, j ∈ Set.Ico m (m + k) ∧ p ∣ j := by
  induction k with
  | zero =>
      rw [Nat.ascFactorial_zero] at h
      exact (hp.not_dvd_one h).elim
  | succ k ih =>
      rw [Nat.ascFactorial_succ] at h
      rcases hp.dvd_mul.mp h with hp_dvd | hp_dvd
      · exact ⟨m + k, ⟨by omega, by omega⟩, hp_dvd⟩
      · obtain ⟨j, hj, hpj⟩ := ih hp_dvd
        have hhi : j < m + Nat.succ k := by
          have : j < m + k := hj.2
          omega
        exact ⟨j, ⟨hj.1, hhi⟩, hpj⟩

lemma choose_le_pow_primesBelow_card_of_prime_factors_below
    {N k : ℕ} (hkn : k ≤ N) (hN : 0 < N)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ Nat.choose N k → p < k + 1) :
    Nat.choose N k ≤ N ^ (k + 1).primesBelow.card := by
  classical
  let s := (Finset.range (N + 1)).filter (fun p => p ∈ (k + 1).primesBelow)
  let f := fun p => p ^ (Nat.choose N k).factorization p
  have hs_subset : s ⊆ Finset.range (N + 1) := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hprod_eq : (∏ p ∈ Finset.range (N + 1), f p) = ∏ p ∈ s, f p := by
    symm
    refine Finset.prod_subset hs_subset ?_
    intro p hp_range hp_not_s
    have hp_not_primesBelow : p ∉ (k + 1).primesBelow := by
      intro hp_mem
      exact hp_not_s (by simp [s, hp_range, hp_mem])
    by_cases hfac : (Nat.choose N k).factorization p = 0
    · simp [f, hfac]
    · have hp_prime : p.Prime := by
        by_contra hp_not_prime
        exact hfac (Nat.factorization_eq_zero_of_not_prime (Nat.choose N k) hp_not_prime)
      have hp_dvd : p ∣ Nat.choose N k := Nat.dvd_of_factorization_pos hfac
      exact (hp_not_primesBelow (Nat.mem_primesBelow.mpr ⟨hsmall p hp_prime hp_dvd, hp_prime⟩)).elim
  have hs_card : s.card ≤ (k + 1).primesBelow.card := by
    refine Finset.card_le_card ?_
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  calc
    Nat.choose N k = ∏ p ∈ Finset.range (N + 1), f p := by
      rw [Nat.prod_pow_factorization_choose N k hkn]
    _ = ∏ p ∈ s, f p := hprod_eq
    _ ≤ ∏ _p ∈ s, N := by
      refine Finset.prod_le_prod' ?_
      intro p hp
      exact Nat.pow_factorization_choose_le hN
    _ = N ^ s.card := by
      rw [Finset.prod_const]
    _ ≤ N ^ (k + 1).primesBelow.card := Nat.pow_le_pow_right hN hs_card

theorem exists_large_prime_factor_of_choose_gt_pow_prime_count
    {m k : ℕ} (hk : 0 < k) (hm : k < m)
    (hgt : (m + k - 1) ^ (k + 1).primesBelow.card < Nat.choose (m + k - 1) k) :
    ∃ j p : ℕ, j ∈ Set.Ico m (m + k) ∧ p.Prime ∧ k < p ∧ p ∣ j := by
  by_contra hno
  have hno' :
      ∀ j p : ℕ, j ∈ Set.Ico m (m + k) → p.Prime → k < p → p ∣ j → False := by
    intro j p hj hp hkp hpj
    exact hno ⟨j, p, hj, hp, hkp, hpj⟩
  have hm_pos : 0 < m := by omega
  have hN_pos : 0 < m + k - 1 := by omega
  have hkN : k ≤ m + k - 1 := by omega
  have hasc_choose : m.ascFactorial k = k.factorial * Nat.choose (m + k - 1) k := by
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm_pos)
    have hm_add : m - 1 + k = m + k - 1 := by omega
    simpa [hm_sub, hm_add] using Nat.ascFactorial_eq_factorial_mul_choose (m - 1) k
  have hsmall :
      ∀ p : ℕ, p.Prime → p ∣ Nat.choose (m + k - 1) k → p < k + 1 := by
    intro p hp hp_choose
    have hp_asc : p ∣ m.ascFactorial k := by
      rw [hasc_choose]
      exact dvd_mul_of_dvd_right hp_choose k.factorial
    obtain ⟨j, hj, hpj⟩ := exists_mem_Ico_dvd_of_prime_dvd_ascFactorial hp hp_asc
    have hpk : p ≤ k := by
      by_contra hnot
      exact hno' j p hj hp (Nat.lt_of_not_ge hnot) hpj
    exact Nat.lt_succ_iff.mpr hpk
  have hle :
      Nat.choose (m + k - 1) k ≤ (m + k - 1) ^ (k + 1).primesBelow.card :=
    choose_le_pow_primesBelow_card_of_prime_factors_below hkN hN_pos hsmall
  exact (not_lt_of_ge hle) hgt

lemma succ_pow_mul_sub_le_pow_mul_succ {N r : ℕ} (hr : r ≤ N + 1) :
    (N + 1) ^ r * (N + 1 - r) ≤ N ^ r * (N + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr' : r ≤ N + 1 := by omega
      have ih' := ih hr'
      have hsub : N + 1 - (r + 1) = N - r := by omega
      have hsub2 : N + 1 - r = N - r + 1 := by omega
      have hmul_step : (N + 1) * (N - r) ≤ N * (N + 1 - r) := by
        rw [hsub2, Nat.mul_add, Nat.mul_one, Nat.succ_mul]
        exact Nat.add_le_add_left (Nat.sub_le N r) (N * (N - r))
      calc
        (N + 1) ^ (r + 1) * (N + 1 - (r + 1))
            = (N + 1) ^ r * ((N + 1) * (N - r)) := by
              rw [pow_succ, hsub]
              ring
        _ ≤ (N + 1) ^ r * (N * (N + 1 - r)) :=
              Nat.mul_le_mul_left _ hmul_step
        _ = ((N + 1) ^ r * (N + 1 - r)) * N := by ring
        _ ≤ (N ^ r * (N + 1)) * N := Nat.mul_le_mul_right _ ih'
        _ = N ^ (r + 1) * (N + 1) := by
              rw [pow_succ]
              ring

lemma choose_inequality_succ {N k r : ℕ} (hkN : k ≤ N) (hrk : r ≤ k)
    (h : N ^ r < Nat.choose N k) :
    (N + 1) ^ r < Nat.choose (N + 1) k := by
  have hleft_le : (N + 1) ^ r * (N + 1 - k) ≤ N ^ r * (N + 1) := by
    calc
      (N + 1) ^ r * (N + 1 - k)
          ≤ (N + 1) ^ r * (N + 1 - r) :=
            Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hrk (N + 1))
      _ ≤ N ^ r * (N + 1) := succ_pow_mul_sub_le_pow_mul_succ (N := N) (r := r) (by omega)
  have hright_lt : N ^ r * (N + 1) < Nat.choose N k * (N + 1) :=
    Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos N)
  have hprod_lt :
      (N + 1) ^ r * (N + 1 - k) < Nat.choose (N + 1) k * (N + 1 - k) := by
    calc
      (N + 1) ^ r * (N + 1 - k) ≤ N ^ r * (N + 1) := hleft_le
      _ < Nat.choose N k * (N + 1) := hright_lt
      _ = Nat.choose (N + 1) k * (N + 1 - k) := Nat.choose_mul_succ_eq N k
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

lemma pow_le_pow_mul_choose (n k : ℕ) (hk : k ≤ n) :
    n ^ k ≤ k ^ k * Nat.choose n k := by
  refine Nat.le_induction (m := k)
    (motive := fun N _ => N ^ k ≤ k ^ k * Nat.choose N k) ?_ ?_ n hk
  · simp
  · intro N hkN ih
    have hsub_pos : 0 < N + 1 - k := by omega
    refine Nat.le_of_mul_le_mul_right ?_ hsub_pos
    calc
      (N + 1) ^ k * (N + 1 - k) ≤ N ^ k * (N + 1) :=
        succ_pow_mul_sub_le_pow_mul_succ (N := N) (r := k) (by omega)
      _ ≤ (k ^ k * Nat.choose N k) * (N + 1) :=
        Nat.mul_le_mul_right _ ih
      _ = k ^ k * (Nat.choose N k * (N + 1)) := by ring
      _ = k ^ k * (Nat.choose (N + 1) k * (N + 1 - k)) := by
        rw [Nat.choose_mul_succ_eq]
      _ = (k ^ k * Nat.choose (N + 1) k) * (N + 1 - k) := by ring

lemma primesBelow_succ_card_le (k : ℕ) : (k + 1).primesBelow.card ≤ k := by
  have hsubset : (k + 1).primesBelow ⊆ Finset.Icc 1 k := by
    intro p hp
    rw [Finset.mem_Icc]
    have hlt : p < k + 1 := Nat.lt_of_mem_primesBelow hp
    have hprime : p.Prime := Nat.prime_of_mem_primesBelow hp
    exact ⟨hprime.one_lt.le, Nat.lt_succ_iff.mp hlt⟩
  have hcard := Finset.card_le_card hsubset
  simpa using hcard

lemma choose_inequality_succ_start {m k : ℕ} (hk : 0 < k) (hm : k < m)
    (h : (m + k - 1) ^ (k + 1).primesBelow.card < Nat.choose (m + k - 1) k) :
    (m + 1 + k - 1) ^ (k + 1).primesBelow.card <
      Nat.choose (m + 1 + k - 1) k := by
  have hN : k ≤ m + k - 1 := by omega
  have hsucc := choose_inequality_succ (N := m + k - 1) (k := k)
    (r := (k + 1).primesBelow.card) hN (primesBelow_succ_card_le k) h
  have hN' : m + k - 1 + 1 = m + 1 + k - 1 := by omega
  simpa [hN'] using hsucc

lemma choose_inequality_of_ge_start {m₀ m k : ℕ} (hk : 0 < k) (hm₀ : k < m₀)
    (hle : m₀ ≤ m)
    (hbase : (m₀ + k - 1) ^ (k + 1).primesBelow.card < Nat.choose (m₀ + k - 1) k) :
    (m + k - 1) ^ (k + 1).primesBelow.card < Nat.choose (m + k - 1) k := by
  exact Nat.le_induction (m := m₀)
    (motive := fun n _ =>
      (n + k - 1) ^ (k + 1).primesBelow.card < Nat.choose (n + k - 1) k)
    hbase
    (fun n hn ih => choose_inequality_succ_start hk (by omega) ih)
    m hle

lemma primesBelow_succ_card_le_third {k : ℕ} (hk : 49 ≤ k) :
    (k + 1).primesBelow.card ≤ k / 3 := by
  classical
  let ones : Finset ℕ := (Finset.Icc 0 (k / 6)).image fun t => 6 * t + 1
  let fives : Finset ℕ := (Finset.Icc 0 (k / 6)).image fun t => 6 * t + 5
  let base : Finset ℕ := insert 2 (insert 3 (ones ∪ fives))
  let trimmed : Finset ℕ := (((base.erase 1).erase 25).erase 35).erase 49
  have h1_base : 1 ∈ base := by
    dsimp [base, ones]
    refine Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
      Finset.mem_union.mpr <| Or.inl ?_
    rw [Finset.mem_image]
    refine ⟨0, ?_, by norm_num⟩
    rw [Finset.mem_Icc]
    omega
  have h25_base : 25 ∈ base := by
    have h4 : 4 ≤ k / 6 := by omega
    dsimp [base, ones]
    refine Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
      Finset.mem_union.mpr <| Or.inl ?_
    rw [Finset.mem_image]
    refine ⟨4, ?_, by norm_num⟩
    rw [Finset.mem_Icc]
    omega
  have h35_base : 35 ∈ base := by
    have h5 : 5 ≤ k / 6 := by omega
    dsimp [base, fives]
    refine Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
      Finset.mem_union.mpr <| Or.inr ?_
    rw [Finset.mem_image]
    refine ⟨5, ?_, by norm_num⟩
    rw [Finset.mem_Icc]
    omega
  have h49_base : 49 ∈ base := by
    have h8 : 8 ≤ k / 6 := by omega
    dsimp [base, ones]
    refine Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
      Finset.mem_union.mpr <| Or.inl ?_
    rw [Finset.mem_image]
    refine ⟨8, ?_, by norm_num⟩
    rw [Finset.mem_Icc]
    omega
  have hsubset : (k + 1).primesBelow ⊆ trimmed := by
    intro p hp_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp_mem
    have hp_le_k : p ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hp_mem)
    have hp_base : p ∈ base := by
      by_cases hp_two : p = 2
      · exact Finset.mem_insert.mpr (Or.inl hp_two)
      by_cases hp_three : p = 3
      · exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr (Or.inl hp_three)
      have hmod_lt : p % 6 < 6 := Nat.mod_lt p (by norm_num)
      interval_cases hmod : p % 6
      · have hmod2 : p % 2 = 0 := by omega
        have h2dvd : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hmod2
        have hp_eq_two : p = 2 :=
          (hp_prime.dvd_iff_eq (by norm_num : 2 ≠ 1)).mp h2dvd
        exact (hp_two hp_eq_two).elim
      · have hp_eq : 6 * (p / 6) + 1 = p := by
          have hdivmod := Nat.div_add_mod p 6
          omega
        have hp_div_mem : p / 6 ∈ Finset.Icc 0 (k / 6) := by
          rw [Finset.mem_Icc]
          exact ⟨Nat.zero_le _, Nat.div_le_div_right hp_le_k⟩
        have hp_ones : p ∈ ones := by
          rw [Finset.mem_image]
          exact ⟨p / 6, hp_div_mem, hp_eq⟩
        exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
          Finset.mem_union.mpr <| Or.inl hp_ones
      · have hmod2 : p % 2 = 0 := by omega
        have h2dvd : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hmod2
        have hp_eq_two : p = 2 :=
          (hp_prime.dvd_iff_eq (by norm_num : 2 ≠ 1)).mp h2dvd
        exact (hp_two hp_eq_two).elim
      · have hmod3 : p % 3 = 0 := by omega
        have h3dvd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hmod3
        have hp_eq_three : p = 3 :=
          (hp_prime.dvd_iff_eq (by norm_num : 3 ≠ 1)).mp h3dvd
        exact (hp_three hp_eq_three).elim
      · have hmod2 : p % 2 = 0 := by omega
        have h2dvd : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hmod2
        have hp_eq_two : p = 2 :=
          (hp_prime.dvd_iff_eq (by norm_num : 2 ≠ 1)).mp h2dvd
        exact (hp_two hp_eq_two).elim
      · have hp_eq : 6 * (p / 6) + 5 = p := by
          have hdivmod := Nat.div_add_mod p 6
          omega
        have hp_div_mem : p / 6 ∈ Finset.Icc 0 (k / 6) := by
          rw [Finset.mem_Icc]
          exact ⟨Nat.zero_le _, Nat.div_le_div_right hp_le_k⟩
        have hp_fives : p ∈ fives := by
          rw [Finset.mem_image]
          exact ⟨p / 6, hp_div_mem, hp_eq⟩
        exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
          Finset.mem_union.mpr <| Or.inr hp_fives
    have hp_ne1 : p ≠ 1 := ne_of_gt hp_prime.one_lt
    have hp_ne25 : p ≠ 25 := by
      intro hp_eq
      subst hp_eq
      norm_num at hp_prime
    have hp_ne35 : p ≠ 35 := by
      intro hp_eq
      subst hp_eq
      norm_num at hp_prime
    have hp_ne49 : p ≠ 49 := by
      intro hp_eq
      subst hp_eq
      norm_num at hp_prime
    simpa [trimmed, hp_ne1, hp_ne25, hp_ne35, hp_ne49] using hp_base
  have hbase_card : base.card ≤ 2 * (k / 6 + 1) + 2 := by
    have hbase_le : base.card ≤ (ones ∪ fives).card + 2 := by
      dsimp [base]
      calc
        (insert 2 (insert 3 (ones ∪ fives))).card
            ≤ (insert 3 (ones ∪ fives)).card + 1 :=
          Finset.card_insert_le 2 _
        _ ≤ ((ones ∪ fives).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le 3 _) 1
        _ = (ones ∪ fives).card + 2 := by omega
    have hunion_le : (ones ∪ fives).card ≤ ones.card + fives.card :=
      Finset.card_union_le ones fives
    have hones_card : ones.card ≤ k / 6 + 1 := by
      calc
        ones.card ≤ (Finset.Icc 0 (k / 6)).card := Finset.card_image_le
        _ = k / 6 + 1 := by
          rw [Nat.card_Icc]
          omega
    have hfives_card : fives.card ≤ k / 6 + 1 := by
      calc
        fives.card ≤ (Finset.Icc 0 (k / 6)).card := Finset.card_image_le
        _ = k / 6 + 1 := by
          rw [Nat.card_Icc]
          omega
    omega
  have htrim_card : trimmed.card = base.card - 4 := by
    have h25_after1 : 25 ∈ base.erase 1 := by
      rw [Finset.mem_erase]
      exact ⟨by norm_num, h25_base⟩
    have h35_after25 : 35 ∈ (base.erase 1).erase 25 := by
      simp [h35_base]
    have h49_after35 : 49 ∈ ((base.erase 1).erase 25).erase 35 := by
      simp [h49_base]
    dsimp [trimmed]
    rw [Finset.card_erase_of_mem h49_after35]
    rw [Finset.card_erase_of_mem h35_after25]
    rw [Finset.card_erase_of_mem h25_after1]
    rw [Finset.card_erase_of_mem h1_base]
    omega
  calc
    (k + 1).primesBelow.card ≤ trimmed.card := Finset.card_le_card hsubset
    _ = base.card - 4 := htrim_card
    _ ≤ (2 * (k / 6 + 1) + 2) - 4 := Nat.sub_le_sub_right hbase_card 4
    _ ≤ k / 3 := by omega

lemma prime_coprime_210 {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp7 : p ≠ 7) :
    p.Coprime 210 := by
  rw [hp.coprime_iff_not_dvd]
  intro hdiv
  have hdiv' : p ∣ 2 * (3 * (5 * 7)) := by
    simpa [show 210 = 2 * (3 * (5 * 7)) by norm_num] using hdiv
  rcases hp.dvd_mul.mp hdiv' with h2 | hrest
  · have hp_eq : p = 2 := by
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hp_ge : 2 ≤ p := hp.two_le
      omega
    exact hp2 hp_eq
  rcases hp.dvd_mul.mp hrest with h3 | hrest
  · have hp_eq : p = 3 := by
      have hp_le : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3
      have hp_ge : 2 ≤ p := hp.two_le
      interval_cases p
      · exact (hp2 rfl).elim
      · rfl
    exact hp3 hp_eq
  rcases hp.dvd_mul.mp hrest with h5 | h7
  · have hp_eq : p = 5 := by
      have hp_le : p ≤ 5 := Nat.le_of_dvd (by norm_num) h5
      have hp_ge : 2 ≤ p := hp.two_le
      interval_cases p
      · exact (hp2 rfl).elim
      · exact (hp3 rfl).elim
      · norm_num at hp
      · rfl
    exact hp5 hp_eq
  · have hp_eq : p = 7 := by
      have hp_le : p ≤ 7 := Nat.le_of_dvd (by norm_num) h7
      have hp_ge : 2 ≤ p := hp.two_le
      interval_cases p
      · exact (hp2 rfl).elim
      · exact (hp3 rfl).elim
      · norm_num at hp
      · exact (hp5 rfl).elim
      · norm_num at hp
      · rfl
    exact hp7 hp_eq

lemma coprime_mod_210 {p : ℕ} (hcop : p.Coprime 210) : (p % 210).Coprime 210 := by
  rw [Nat.Coprime]
  rw [← Nat.gcd_rec 210 p, Nat.gcd_comm 210 p]
  exact hcop

lemma primesBelow_succ_card_le_fourth {k : ℕ} (hk : 2500 ≤ k) :
    (k + 1).primesBelow.card ≤ k / 4 := by
  classical
  let residues : Finset ℕ := (Finset.range 210).filter (fun r => Nat.Coprime r 210)
  let candidates : Finset ℕ := (Finset.Icc 0 (k / 210)).biUnion fun q =>
    residues.image fun r => 210 * q + r
  let base : Finset ℕ := insert 2 (insert 3 (insert 5 (insert 7 candidates)))
  have hsubset : (k + 1).primesBelow ⊆ base := by
    intro p hp_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp_mem
    have hp_le_k : p ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hp_mem)
    by_cases hp2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl hp2)
    by_cases hp3 : p = 3
    · exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inl hp3
    by_cases hp5 : p = 5
    · exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
        Finset.mem_insert.mpr <| Or.inl hp5
    by_cases hp7 : p = 7
    · exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
        Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inl hp7
    have hcop : p.Coprime 210 := prime_coprime_210 hp_prime hp2 hp3 hp5 hp7
    have hres : p % 210 ∈ residues := by
      dsimp [residues]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt p (by norm_num)), coprime_mod_210 hcop⟩
    have hq : p / 210 ∈ Finset.Icc 0 (k / 210) := by
      rw [Finset.mem_Icc]
      exact ⟨Nat.zero_le _, Nat.div_le_div_right hp_le_k⟩
    have hp_eq : 210 * (p / 210) + p % 210 = p := Nat.div_add_mod p 210
    have hmem_cand : p ∈ candidates := by
      dsimp [candidates]
      rw [Finset.mem_biUnion]
      refine ⟨p / 210, hq, ?_⟩
      rw [Finset.mem_image]
      exact ⟨p % 210, hres, hp_eq⟩
    exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr <|
      Finset.mem_insert.mpr <| Or.inr <| Finset.mem_insert.mpr <| Or.inr hmem_cand
  have hres_card : residues.card = 48 := by decide
  have hcand_card : candidates.card ≤ (k / 210 + 1) * 48 := by
    calc
      candidates.card ≤ (Finset.Icc 0 (k / 210)).card * 48 := by
        refine Finset.card_biUnion_le_card_mul _ _ 48 ?_
        intro q hq
        calc
          ((residues.image fun r => 210 * q + r).card) ≤ residues.card :=
            Finset.card_image_le
          _ = 48 := hres_card
      _ = (k / 210 + 1) * 48 := by
        rw [Nat.card_Icc]
        omega
  have hbase_card : base.card ≤ candidates.card + 4 := by
    dsimp [base]
    calc
      (insert 2 (insert 3 (insert 5 (insert 7 candidates)))).card
          ≤ (insert 3 (insert 5 (insert 7 candidates))).card + 1 :=
        Finset.card_insert_le 2 _
      _ ≤ ((insert 5 (insert 7 candidates)).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le 3 _) 1
      _ ≤ (((insert 7 candidates).card + 1) + 1) + 1 := by
        exact Nat.add_le_add_right
          (Nat.add_le_add_right (Finset.card_insert_le 5 _) 1) 1
      _ ≤ (((candidates.card + 1) + 1) + 1) + 1 := by
        exact Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le 7 _) 1) 1) 1
      _ = candidates.card + 4 := by omega
  calc
    (k + 1).primesBelow.card ≤ base.card := Finset.card_le_card hsubset
    _ ≤ candidates.card + 4 := hbase_card
    _ ≤ (k / 210 + 1) * 48 + 4 := Nat.add_le_add_right hcand_card 4
    _ ≤ k / 4 := by omega

lemma ascFactorial_eq_factorial_mul_choose_start {m k : ℕ} (hm : 0 < m) :
    m.ascFactorial k = k.factorial * Nat.choose (m + k - 1) k := by
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm)
  have hm_add : m - 1 + k = m + k - 1 := by omega
  simpa [hm_sub, hm_add] using Nat.ascFactorial_eq_factorial_mul_choose (m - 1) k

theorem sylvester_schur_of_power_gap
    (n i r : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2)
    (hr_count : (i + 1).primesBelow.card ≤ r)
    (hgap : i ^ i * n ^ r < n ^ i) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  have hi_le_n : i ≤ n := le_trans hi_half (Nat.div_le_self n 2)
  have hn_pos : 0 < n := by omega
  by_contra hno
  have hsmall :
      ∀ p : ℕ, p.Prime → p ∣ Nat.choose n i → p < i + 1 := by
    intro p hp hp_choose
    by_contra hnot
    have hip : i < p := by omega
    exact hno ⟨p, hp, hip, hp_choose⟩
  have hchoose_le_count :
      Nat.choose n i ≤ n ^ (i + 1).primesBelow.card :=
    choose_le_pow_primesBelow_card_of_prime_factors_below hi_le_n hn_pos hsmall
  have hchoose_le : Nat.choose n i ≤ n ^ r :=
    hchoose_le_count.trans (Nat.pow_le_pow_right hn_pos hr_count)
  have hlower : n ^ i ≤ i ^ i * Nat.choose n i :=
    pow_le_pow_mul_choose n i hi_le_n
  have hupper : i ^ i * Nat.choose n i ≤ i ^ i * n ^ r :=
    Nat.mul_le_mul_left _ hchoose_le
  exact (not_lt_of_ge (hlower.trans hupper)) hgap

lemma choose_le_pow_sqrt_mul_primorial_third_of_no_large_prime
    {n k : ℕ} (hn : 0 < n) (hk_half : k ≤ n / 2)
    (hno : ∀ p : ℕ, p.Prime → k < p → ¬ p ∣ Nat.choose n k) :
    Nat.choose n k ≤ n ^ n.sqrt * primorial (n / 3) := by
  classical
  have hk_le_n : k ≤ n := le_trans hk_half (Nat.div_le_self n 2)
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun p => p.Prime
  let small : Finset ℕ := S.filter fun p => p ≤ n.sqrt
  let medium : Finset ℕ := S.filter fun p => ¬ p ≤ n.sqrt
  let supportedMedium : Finset ℕ := medium.filter fun p => p ≤ n / 3
  let f := fun p : ℕ => p ^ (Nat.choose n k).factorization p
  have hchoose_prod : Nat.choose n k = ∏ p ∈ S, f p := by
    symm
    calc
      ∏ p ∈ S, f p = ∏ p ∈ Finset.range (n + 1), f p := by
        dsimp [S]
        exact Finset.prod_filter_of_ne fun p _ hp_ne_one => by
          by_contra hp_not_prime
          exact hp_ne_one (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hp_not_prime])
      _ = Nat.choose n k := Nat.prod_pow_factorization_choose n k hk_le_n
  have hsmall_card : small.card ≤ n.sqrt := by
    have hsubset : small ⊆ Finset.Icc 1 n.sqrt := by
      intro p hp
      rw [Finset.mem_Icc]
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hple : p ≤ n.sqrt := (Finset.mem_filter.mp hp).2
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      exact ⟨hp_prime.one_lt.le, hple⟩
    have hcard := Finset.card_le_card hsubset
    have hIcc : (Finset.Icc 1 n.sqrt).card = n.sqrt := by
      rw [Nat.card_Icc]
      omega
    simpa [hIcc] using hcard
  have hsmall_le : ∏ p ∈ small, f p ≤ n ^ n.sqrt := by
    calc
      ∏ p ∈ small, f p ≤ ∏ _p ∈ small, n := by
        refine Finset.prod_le_prod' ?_
        intro p _hp
        exact Nat.pow_factorization_choose_le hn
      _ = n ^ small.card := by rw [Finset.prod_const]
      _ ≤ n ^ n.sqrt := Nat.pow_le_pow_right hn hsmall_card
  have hmedium_eq_supported : ∏ p ∈ medium, f p = ∏ p ∈ supportedMedium, f p := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) ?_
    intro p hp_medium hp_not_supported
    have hp_not_third : ¬ p ≤ n / 3 := by
      intro hp_third
      exact hp_not_supported (Finset.mem_filter.mpr ⟨hp_medium, hp_third⟩)
    have hpS : p ∈ S := (Finset.mem_filter.mp hp_medium).1
    have hp_not_small : ¬ p ≤ n.sqrt := (Finset.mem_filter.mp hp_medium).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
    by_cases hkp : k < p
    · have hfac : (Nat.choose n k).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hno p hp_prime hkp)
      simp [f, hfac]
    · have hpk : p ≤ k := Nat.le_of_not_gt hkp
      have hpnk : p ≤ n - k := by omega
      have hp_ne_two : p ≠ 2 := by
        intro hp_two
        subst p
        have h4n : 4 ≤ n := by omega
        have hsqrt : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa using h4n)
        exact hp_not_small hsqrt
      have hn_lt_3p : n < 3 * p := by
        have hp_gt_third : n / 3 < p := Nat.lt_of_not_ge hp_not_third
        rwa [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3), mul_comm] at hp_gt_third
      have hfac : (Nat.choose n k).factorization p = 0 :=
        Nat.factorization_choose_of_lt_three_mul hp_ne_two hpk hpnk hn_lt_3p
      simp [f, hfac]
  have hmedium_le : ∏ p ∈ medium, f p ≤ primorial (n / 3) := by
    have hsupp_le : ∏ p ∈ supportedMedium, f p ≤ ∏ p ∈ supportedMedium, p := by
      refine Finset.prod_le_prod' ?_
      intro p hp
      have hp_medium : p ∈ medium := (Finset.mem_filter.mp hp).1
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_medium).1
      have hp_not_small : ¬ p ≤ n.sqrt := (Finset.mem_filter.mp hp_medium).2
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hp_large : n < p ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_of_not_ge hp_not_small)
      have hfac_le : (Nat.choose n k).factorization p ≤ 1 :=
        Nat.factorization_choose_le_one hp_large
      exact (Nat.pow_le_pow_right hp_prime.one_lt.le hfac_le).trans_eq (by rw [pow_one])
    have hsupp_subset :
        supportedMedium ⊆ (Finset.range (n / 3 + 1)).filter fun p => p.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range]
      have hp_medium : p ∈ medium := (Finset.mem_filter.mp hp).1
      have hp_third : p ≤ n / 3 := (Finset.mem_filter.mp hp).2
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_medium).1
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      exact ⟨Nat.lt_succ_iff.mpr hp_third, hp_prime⟩
    have hprimorial :
        ∏ p ∈ supportedMedium, p ≤ primorial (n / 3) := by
      simpa [primorial] using
        (Finset.prod_le_prod_of_subset_of_one_le' (f := fun p : ℕ => p) hsupp_subset
          (fun p hp hp_not => by
            have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
            exact hp_prime.one_lt.le))
    calc
      ∏ p ∈ medium, f p = ∏ p ∈ supportedMedium, f p := hmedium_eq_supported
      _ ≤ ∏ p ∈ supportedMedium, p := hsupp_le
      _ ≤ primorial (n / 3) := hprimorial
  calc
    Nat.choose n k = ∏ p ∈ S, f p := hchoose_prod
    _ = (∏ p ∈ small, f p) * ∏ p ∈ medium, f p := by
      dsimp [small, medium]
      rw [Finset.prod_filter_mul_prod_filter_not]
    _ ≤ n ^ n.sqrt * primorial (n / 3) := Nat.mul_le_mul hsmall_le hmedium_le

lemma choose_le_pow_sqrt_mul_primorial_index_of_no_large_prime
    {n k : ℕ} (hn : 0 < n) (hk_half : k ≤ n / 2)
    (hno : ∀ p : ℕ, p.Prime → k < p → ¬ p ∣ Nat.choose n k) :
    Nat.choose n k ≤ n ^ n.sqrt * primorial k := by
  classical
  have hk_le_n : k ≤ n := le_trans hk_half (Nat.div_le_self n 2)
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun p => p.Prime
  let small : Finset ℕ := S.filter fun p => p ≤ n.sqrt
  let medium : Finset ℕ := S.filter fun p => ¬ p ≤ n.sqrt
  let supportedMedium : Finset ℕ := medium.filter fun p => p ≤ k
  let f := fun p : ℕ => p ^ (Nat.choose n k).factorization p
  have hchoose_prod : Nat.choose n k = ∏ p ∈ S, f p := by
    symm
    calc
      ∏ p ∈ S, f p = ∏ p ∈ Finset.range (n + 1), f p := by
        dsimp [S]
        exact Finset.prod_filter_of_ne fun p _ hp_ne_one => by
          by_contra hp_not_prime
          exact hp_ne_one (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hp_not_prime])
      _ = Nat.choose n k := Nat.prod_pow_factorization_choose n k hk_le_n
  have hsmall_card : small.card ≤ n.sqrt := by
    have hsubset : small ⊆ Finset.Icc 1 n.sqrt := by
      intro p hp
      rw [Finset.mem_Icc]
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hple : p ≤ n.sqrt := (Finset.mem_filter.mp hp).2
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      exact ⟨hp_prime.one_lt.le, hple⟩
    have hcard := Finset.card_le_card hsubset
    have hIcc : (Finset.Icc 1 n.sqrt).card = n.sqrt := by
      rw [Nat.card_Icc]
      omega
    simpa [hIcc] using hcard
  have hsmall_le : ∏ p ∈ small, f p ≤ n ^ n.sqrt := by
    calc
      ∏ p ∈ small, f p ≤ ∏ _p ∈ small, n := by
        refine Finset.prod_le_prod' ?_
        intro p _hp
        exact Nat.pow_factorization_choose_le hn
      _ = n ^ small.card := by rw [Finset.prod_const]
      _ ≤ n ^ n.sqrt := Nat.pow_le_pow_right hn hsmall_card
  have hmedium_eq_supported : ∏ p ∈ medium, f p = ∏ p ∈ supportedMedium, f p := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) ?_
    intro p hp_medium hp_not_supported
    have hp_not_le_k : ¬ p ≤ k := by
      intro hp_le_k
      exact hp_not_supported (Finset.mem_filter.mpr ⟨hp_medium, hp_le_k⟩)
    have hpS : p ∈ S := (Finset.mem_filter.mp hp_medium).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
    have hkp : k < p := Nat.lt_of_not_ge hp_not_le_k
    have hfac : (Nat.choose n k).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hno p hp_prime hkp)
    simp [f, hfac]
  have hmedium_le : ∏ p ∈ medium, f p ≤ primorial k := by
    have hsupp_le : ∏ p ∈ supportedMedium, f p ≤ ∏ p ∈ supportedMedium, p := by
      refine Finset.prod_le_prod' ?_
      intro p hp
      have hp_medium : p ∈ medium := (Finset.mem_filter.mp hp).1
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_medium).1
      have hp_not_small : ¬ p ≤ n.sqrt := (Finset.mem_filter.mp hp_medium).2
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hp_large : n < p ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_of_not_ge hp_not_small)
      have hfac_le : (Nat.choose n k).factorization p ≤ 1 :=
        Nat.factorization_choose_le_one hp_large
      exact (Nat.pow_le_pow_right hp_prime.one_lt.le hfac_le).trans_eq (by rw [pow_one])
    have hsupp_subset :
        supportedMedium ⊆ (Finset.range (k + 1)).filter fun p => p.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range]
      have hp_medium : p ∈ medium := (Finset.mem_filter.mp hp).1
      have hp_le_k : p ≤ k := (Finset.mem_filter.mp hp).2
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_medium).1
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpS).2
      exact ⟨Nat.lt_succ_iff.mpr hp_le_k, hp_prime⟩
    have hprimorial :
        ∏ p ∈ supportedMedium, p ≤ primorial k := by
      simpa [primorial] using
        (Finset.prod_le_prod_of_subset_of_one_le' (f := fun p : ℕ => p) hsupp_subset
          (fun p hp hp_not => by
            have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
            exact hp_prime.one_lt.le))
    calc
      ∏ p ∈ medium, f p = ∏ p ∈ supportedMedium, f p := hmedium_eq_supported
      _ ≤ ∏ p ∈ supportedMedium, p := hsupp_le
      _ ≤ primorial k := hprimorial
  calc
    Nat.choose n k = ∏ p ∈ S, f p := hchoose_prod
    _ = (∏ p ∈ small, f p) * ∏ p ∈ medium, f p := by
      dsimp [small, medium]
      rw [Finset.prod_filter_mul_prod_filter_not]
    _ ≤ n ^ n.sqrt * primorial k := Nat.mul_le_mul hsmall_le hmedium_le

lemma centralBinom_le_choose_of_half {n i : ℕ} (hi_half : i ≤ n / 2) :
    i.centralBinom ≤ Nat.choose n i := by
  have htwice : 2 * i ≤ n := by omega
  simpa [Nat.centralBinom] using Nat.choose_le_choose i htwice

lemma pow_mul_ascFactorial_le_pow_mul_ascFactorial_of_twice_le
    {n i : ℕ} (htwice : 2 * i ≤ n) :
    n ^ i * (i + 1).ascFactorial i ≤
      (2 * i) ^ i * (n - i + 1).ascFactorial i := by
  rw [Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range]
  calc
    n ^ i * (∏ t ∈ Finset.range i, (i + 1 + t))
        = (∏ _t ∈ Finset.range i, n) *
            ∏ t ∈ Finset.range i, (i + 1 + t) := by
          rw [Finset.prod_const, Finset.card_range]
    _ = ∏ t ∈ Finset.range i, (n * (i + 1 + t)) := by
          rw [Finset.prod_mul_distrib]
    _ ≤ ∏ t ∈ Finset.range i, ((2 * i) * (n - i + 1 + t)) := by
          refine Finset.prod_le_prod' ?_
          intro t ht
          rw [Finset.mem_range] at ht
          have hni : i ≤ n := by omega
          zify [hni] at *
          nlinarith [htwice, ht]
    _ = (∏ _t ∈ Finset.range i, (2 * i)) *
          ∏ t ∈ Finset.range i, (n - i + 1 + t) := by
          rw [Finset.prod_mul_distrib]
    _ = (2 * i) ^ i * ∏ t ∈ Finset.range i, (n - i + 1 + t) := by
          rw [Finset.prod_const, Finset.card_range]

lemma pow_mul_centralBinom_le_pow_mul_choose_of_half
    {n i : ℕ} (hi_half : i ≤ n / 2) :
    n ^ i * i.centralBinom ≤ (2 * i) ^ i * Nat.choose n i := by
  have htwice : 2 * i ≤ n := by omega
  have hm_pos : 0 < n - i + 1 := by omega
  have htop : n - i + 1 + i - 1 = n := by omega
  have hratio :=
    pow_mul_ascFactorial_le_pow_mul_ascFactorial_of_twice_le (n := n) (i := i) htwice
  refine Nat.le_of_mul_le_mul_left ?_ i.factorial_pos
  calc
    i.factorial * (n ^ i * i.centralBinom)
        = n ^ i * (i.factorial * i.centralBinom) := by ring
    _ = n ^ i * (i + 1).ascFactorial i := by
          rw [Nat.centralBinom, Nat.ascFactorial_eq_factorial_mul_choose, two_mul]
    _ ≤ (2 * i) ^ i * (n - i + 1).ascFactorial i := hratio
    _ = (2 * i) ^ i * (i.factorial * Nat.choose n i) := by
          rw [ascFactorial_eq_factorial_mul_choose_start (m := n - i + 1) (k := i) hm_pos,
            htop]
    _ = i.factorial * ((2 * i) ^ i * Nat.choose n i) := by ring

theorem sylvester_schur_of_central_primorial_gap
    (n i : ℕ) (hi : 4 ≤ i) (hi_half : i ≤ n / 2)
    (hgap : i * (n ^ n.sqrt * primorial (n / 3)) < 4 ^ i) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  by_contra hno_exists
  have hno : ∀ p : ℕ, p.Prime → i < p → ¬ p ∣ Nat.choose n i := by
    intro p hp hip hp_choose
    exact hno_exists ⟨p, hp, hip, hp_choose⟩
  have hn : 0 < n := by omega
  have hupper :
      Nat.choose n i ≤ n ^ n.sqrt * primorial (n / 3) :=
    choose_le_pow_sqrt_mul_primorial_third_of_no_large_prime hn hi_half hno
  have hcentral_le : i.centralBinom ≤ Nat.choose n i :=
    centralBinom_le_choose_of_half hi_half
  have hlower : 4 ^ i < i * Nat.choose n i :=
    (Nat.four_pow_lt_mul_centralBinom i hi).trans_le
      (Nat.mul_le_mul_left i hcentral_le)
  have hupper_mul :
      i * Nat.choose n i ≤ i * (n ^ n.sqrt * primorial (n / 3)) :=
    Nat.mul_le_mul_left i hupper
  exact (not_lt_of_ge (hlower.trans_le hupper_mul).le) hgap

theorem sylvester_schur_of_central_gap
    (n i : ℕ) (hi : 4 ≤ i) (hi_half : i ≤ n / 2)
    (hgap : i * (n ^ n.sqrt * 4 ^ (n / 3)) < 4 ^ i) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  have hprimorial : primorial (n / 3) ≤ 4 ^ (n / 3) :=
    primorial_le_four_pow (n / 3)
  have hgap' : i * (n ^ n.sqrt * primorial (n / 3)) < 4 ^ i := by
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_left i (Nat.mul_le_mul_left (n ^ n.sqrt) hprimorial)) hgap
  exact sylvester_schur_of_central_primorial_gap n i hi hi_half hgap'

section FiveHalvesCentralGap

open Real

lemma central_gap_of_le_five_halves {n i : ℕ} (hi_large : 4410 ≤ i)
    (hi_half : i ≤ n / 2) (hn_le : 2 * n ≤ 5 * i) :
    i * (n ^ n.sqrt * 4 ^ (n / 3)) < 4 ^ i := by
  let B : ℝ := (5 : ℝ) / 2 * i
  have hn_pos : 0 < n := by omega
  have hn_real_le : (n : ℝ) ≤ B := by
    dsimp [B]
    nlinarith [show (2 : ℝ) * n ≤ (5 : ℝ) * i by exact_mod_cast hn_le]
  have hbase_ge_one : (1 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith [show (1 : ℝ) ≤ i by exact_mod_cast (by omega : 1 ≤ i)]
  have hn_pow_le : (n : ℝ) ^ n.sqrt ≤ B ^ √B := by
    calc
      (n : ℝ) ^ n.sqrt = (n : ℝ) ^ (n.sqrt : ℝ) := by
        rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ √(n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (Nat.succ_le_of_lt hn_pos)) Real.nat_sqrt_le_real_sqrt
      _ ≤ B ^ √(n : ℝ) :=
        Real.rpow_le_rpow (by positivity) hn_real_le (Real.sqrt_nonneg _)
      _ ≤ B ^ √B :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge_one (Real.sqrt_le_sqrt hn_real_le)
  have hdiv_le : ((n / 3 : ℕ) : ℝ) ≤ B / 3 := by
    calc
      ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := Nat.cast_div_le
      _ ≤ B / 3 := by gcongr
  have hfour_le : (4 : ℝ) ^ (n / 3) ≤ 4 ^ (B / 3) := by
    calc
      (4 : ℝ) ^ (n / 3) = (4 : ℝ) ^ ((n / 3 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      _ ≤ 4 ^ (B / 3) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le
  have hrealB : (i : ℝ) * B ^ √B * 4 ^ (B / 3) < 4 ^ (i : ℝ) := by
    simpa [B] using
      real_central_gap_five_halves (x := (i : ℝ)) (by exact_mod_cast hi_large)
  have hcast : ((i * (n ^ n.sqrt * 4 ^ (n / 3))) : ℝ) < ((4 ^ i) : ℝ) := by
    calc
      (i : ℝ) * ((n : ℝ) ^ n.sqrt * (4 : ℝ) ^ (n / 3))
          ≤ (i : ℝ) * (B ^ √B * 4 ^ (B / 3)) := by
            gcongr
      _ = (i : ℝ) * B ^ √B * 4 ^ (B / 3) := by ring
      _ < 4 ^ (i : ℝ) := hrealB
      _ = (4 : ℝ) ^ i := by rw [Real.rpow_natCast]
  exact_mod_cast hcast

theorem sylvester_schur_of_central_five_halves
    (n i : ℕ) (hi_large : 4410 ≤ i) (hi_half : i ≤ n / 2)
    (hn_le : 2 * n ≤ 5 * i) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i :=
  sylvester_schur_of_central_gap n i (by omega) hi_half
    (central_gap_of_le_five_halves hi_large hi_half hn_le)

end FiveHalvesCentralGap

section ScaledPowerDerivativeGap

open Real

lemma scaled_power_gap_of_deriv_bound {n i : ℕ} (hi_large : 4840 ≤ i)
    (hi_half : i ≤ n / 2) (hn_lower : 5 * i ≤ 2 * n)
    (hderiv : ∀ z ∈ Set.Icc (((5 : ℝ) / 2) * i) n,
      √z * (2 + log z) ≤ 2 * (i : ℝ)) :
    i * ((2 * i) ^ i * n ^ n.sqrt) < n ^ i := by
  have hi_pos_nat : 0 < i := by omega
  have hn_pos_nat : 0 < n := by omega
  have hx_large : (4840 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_large
  have hy_lower : (5 : ℝ) / 2 * (i : ℝ) ≤ (n : ℝ) := by
    nlinarith [show (5 : ℝ) * i ≤ 2 * (n : ℝ) by exact_mod_cast hn_lower]
  have hreal :=
    real_scaled_power_of_deriv_bound (x := (i : ℝ)) (y := (n : ℝ))
      hx_large hy_lower hderiv
  have hpow_le : (n : ℝ) ^ n.sqrt ≤ (n : ℝ) ^ √(n : ℝ) := by
    calc
      (n : ℝ) ^ n.sqrt = (n : ℝ) ^ (n.sqrt : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ √(n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (Nat.succ_le_of_lt hn_pos_nat)) Real.nat_sqrt_le_real_sqrt
  have hreal_nat_sqrt :
      (i : ℝ) * (n : ℝ) ^ n.sqrt < ((n : ℝ) / (2 * (i : ℝ))) ^ (i : ℝ) := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hreal
  have hmul_pos : 0 < (2 * (i : ℝ)) ^ i := pow_pos (by positivity) i
  have hreal_scaled :
      (i : ℝ) * ((2 * i : ℕ) ^ i * (n ^ n.sqrt : ℕ)) < (n : ℝ) ^ i := by
    calc
      (i : ℝ) * ((2 * i : ℕ) ^ i * (n ^ n.sqrt : ℕ))
          = (2 * (i : ℝ)) ^ i * ((i : ℝ) * (n : ℝ) ^ n.sqrt) := by
            norm_num [mul_assoc, mul_comm, mul_left_comm]
      _ < (2 * (i : ℝ)) ^ i * (((n : ℝ) / (2 * (i : ℝ))) ^ (i : ℝ)) :=
            mul_lt_mul_of_pos_left hreal_nat_sqrt hmul_pos
      _ = (n : ℝ) ^ i := by
            rw [← Real.rpow_natCast]
            rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * (i : ℝ))
              (by positivity : 0 ≤ (n : ℝ) / (2 * (i : ℝ)))]
            have hbase : (2 * (i : ℝ)) * ((n : ℝ) / (2 * (i : ℝ))) = (n : ℝ) := by
              field_simp [(by positivity : (2 * (i : ℝ)) ≠ 0)]
            rw [hbase, Real.rpow_natCast]
  exact_mod_cast hreal_scaled

end ScaledPowerDerivativeGap

theorem sylvester_schur_of_scaled_central_primorial_gap
    (n i : ℕ) (hi : 4 ≤ i) (hi_half : i ≤ n / 2)
    (hgap : i * ((2 * i) ^ i * (n ^ n.sqrt * primorial i)) < n ^ i * 4 ^ i) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  by_contra hno_exists
  have hno : ∀ p : ℕ, p.Prime → i < p → ¬ p ∣ Nat.choose n i := by
    intro p hp hip hp_choose
    exact hno_exists ⟨p, hp, hip, hp_choose⟩
  have hn : 0 < n := by omega
  have hupper :
      Nat.choose n i ≤ n ^ n.sqrt * primorial i :=
    choose_le_pow_sqrt_mul_primorial_index_of_no_large_prime hn hi_half hno
  have hscaled_lower :
      n ^ i * 4 ^ i < i * ((2 * i) ^ i * Nat.choose n i) := by
    calc
      n ^ i * 4 ^ i < n ^ i * (i * i.centralBinom) := by
        exact Nat.mul_lt_mul_of_pos_left (Nat.four_pow_lt_mul_centralBinom i hi)
          (Nat.pow_pos (a := n) (n := i) hn)
      _ = i * (n ^ i * i.centralBinom) := by ring
      _ ≤ i * ((2 * i) ^ i * Nat.choose n i) :=
        Nat.mul_le_mul_left i (pow_mul_centralBinom_le_pow_mul_choose_of_half hi_half)
  have hscaled_upper :
      i * ((2 * i) ^ i * Nat.choose n i) ≤
        i * ((2 * i) ^ i * (n ^ n.sqrt * primorial i)) := by
    exact Nat.mul_le_mul_left i (Nat.mul_le_mul_left ((2 * i) ^ i) hupper)
  exact (not_lt_of_ge (hscaled_lower.trans_le hscaled_upper).le) hgap

theorem sylvester_schur_of_scaled_central_gap
    (n i : ℕ) (hi : 4 ≤ i) (hi_half : i ≤ n / 2)
    (hgap : i * ((2 * i) ^ i * (n ^ n.sqrt * 4 ^ i)) < n ^ i * 4 ^ i) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  have hprimorial : primorial i ≤ 4 ^ i := primorial_le_four_pow i
  have hgap' :
      i * ((2 * i) ^ i * (n ^ n.sqrt * primorial i)) < n ^ i * 4 ^ i := by
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_left i
        (Nat.mul_le_mul_left ((2 * i) ^ i)
          (Nat.mul_le_mul_left (n ^ n.sqrt) hprimorial))) hgap
  exact sylvester_schur_of_scaled_central_primorial_gap n i hi hi_half hgap'

theorem sylvester_schur_of_scaled_central_power_gap
    (n i : ℕ) (hi : 4 ≤ i) (hi_half : i ≤ n / 2)
    (hgap : i * ((2 * i) ^ i * n ^ n.sqrt) < n ^ i) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  have hgap' :
      i * ((2 * i) ^ i * (n ^ n.sqrt * 4 ^ i)) < n ^ i * 4 ^ i := by
    calc
      i * ((2 * i) ^ i * (n ^ n.sqrt * 4 ^ i))
          = (i * ((2 * i) ^ i * n ^ n.sqrt)) * 4 ^ i := by ring
      _ < n ^ i * 4 ^ i :=
          Nat.mul_lt_mul_of_pos_right hgap
            (Nat.pow_pos (a := 4) (n := i) (by norm_num))
  exact sylvester_schur_of_scaled_central_gap n i hi hi_half hgap'

section ScaledPowerDerivativeCriterion

open Real

lemma scaled_power_gap_of_four_thirds_window {n i : ℕ} (hi_large : 4840 ≤ i)
    (hi_half : i ≤ n / 2) (hn_lower : 5 * i ≤ 2 * n) (hn_upper : n ^ 3 ≤ i ^ 4) :
    i * ((2 * i) ^ i * n ^ n.sqrt) < n ^ i := by
  exact scaled_power_gap_of_deriv_bound (n := n) (i := i) (by omega) hi_half hn_lower (by
    intro z hz
    have hz_pos : 0 < z := by
      have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      nlinarith [hz.1, hi_pos]
    have hz_nonneg : 0 ≤ z := le_of_lt hz_pos
    have hz_cube_le_n : z ^ (3 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hz_nonneg hz.2 3
    have hn_cube : (n : ℝ) ^ (3 : ℕ) ≤ (i : ℝ) ^ (4 : ℕ) := by
      exact_mod_cast hn_upper
    exact real_deriv_bound_four_thirds (x := (i : ℝ)) (y := z)
      (by exact_mod_cast hi_large) hz_pos (hz_cube_le_n.trans hn_cube))

theorem sylvester_schur_of_four_thirds_window
    (n i : ℕ) (hi_large : 4840 ≤ i) (hi_half : i ≤ n / 2)
    (hn_lower : 5 * i ≤ 2 * n) (hn_upper : n ^ 3 ≤ i ^ 4) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i :=
  sylvester_schur_of_scaled_central_power_gap n i (by omega) hi_half
    (scaled_power_gap_of_four_thirds_window hi_large hi_half hn_lower hn_upper)

end ScaledPowerDerivativeCriterion

lemma pow_mul_pow_third_lt_pow_of_cube_lt_sq {n i : ℕ}
    (hi : 0 < i) (hin : i < n) (hlarge : i ^ 3 < n ^ 2) :
    i ^ i * n ^ (i / 3) < n ^ i := by
  let q := i / 3
  have hn_pos : 0 < n := lt_trans hi hin
  have hmod_lt : i % 3 < 3 := Nat.mod_lt i (by norm_num)
  have hdivmod : 3 * (i / 3) + i % 3 = i := Nat.div_add_mod i 3
  have hi_pow_lt : i ^ i < n ^ (i - q) := by
    interval_cases hmod : i % 3
    · have hi_eq : i = 3 * q := by
        dsimp [q] at *
        omega
      have hq_pos : 0 < q := by omega
      calc
        i ^ i = (i ^ 3) ^ q := by
          rw [hi_eq, pow_mul]
        _ < (n ^ 2) ^ q := Nat.pow_lt_pow_left hlarge hq_pos.ne'
        _ = n ^ (2 * q) := by rw [pow_mul]
        _ = n ^ (i - q) := by
          congr 1
          omega
    · have hi_eq : i = 3 * q + 1 := by
        dsimp [q] at *
        omega
      have hcube_le : (i ^ 3) ^ q ≤ (n ^ 2) ^ q :=
        Nat.pow_le_pow_left hlarge.le q
      calc
        i ^ i = (i ^ 3) ^ q * i := by
          rw [hi_eq, pow_add, pow_mul, pow_one]
        _ ≤ (n ^ 2) ^ q * i := Nat.mul_le_mul_right _ hcube_le
        _ < (n ^ 2) ^ q * n :=
          Nat.mul_lt_mul_of_pos_left hin
            (Nat.pow_pos (a := n ^ 2) (n := q) (Nat.pow_pos (a := n) (n := 2) hn_pos))
        _ = n ^ (2 * q + 1) := by
          rw [← pow_mul, ← pow_succ]
        _ = n ^ (i - q) := by
          congr 1
          omega
    · have hi_eq : i = 3 * q + 2 := by
        dsimp [q] at *
        omega
      have hcube_le : (i ^ 3) ^ q ≤ (n ^ 2) ^ q :=
        Nat.pow_le_pow_left hlarge.le q
      have hsquare_lt : i ^ 2 < n ^ 2 :=
        Nat.pow_lt_pow_left hin (by norm_num)
      calc
        i ^ i = (i ^ 3) ^ q * i ^ 2 := by
          rw [hi_eq, pow_add, pow_mul]
        _ ≤ (n ^ 2) ^ q * i ^ 2 := Nat.mul_le_mul_right _ hcube_le
        _ < (n ^ 2) ^ q * n ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hsquare_lt
            (Nat.pow_pos (a := n ^ 2) (n := q) (Nat.pow_pos (a := n) (n := 2) hn_pos))
        _ = n ^ (2 * q + 2) := by
          rw [← pow_mul, ← pow_add]
        _ = n ^ (i - q) := by
          congr 1
          omega
  calc
    i ^ i * n ^ (i / 3) = i ^ i * n ^ q := by rfl
    _ < n ^ (i - q) * n ^ q :=
      Nat.mul_lt_mul_of_pos_right hi_pow_lt (Nat.pow_pos (a := n) (n := q) hn_pos)
    _ = n ^ (i - q + q) := by rw [← pow_add]
    _ = n ^ i := by
      congr 1
      dsimp [q]
      omega

theorem sylvester_schur_of_third_prime_count_bound
    (n i : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2)
    (hr_count : (i + 1).primesBelow.card ≤ i / 3)
    (hlarge : i ^ 3 < n ^ 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  exact sylvester_schur_of_power_gap n i (i / 3) hi hi_half hr_count
    (pow_mul_pow_third_lt_pow_of_cube_lt_sq (by omega) (by omega) hlarge)

theorem sylvester_schur_of_cube_lt_square
    (n i : ℕ) (hi : 49 ≤ i) (hi_half : i ≤ n / 2)
    (hlarge : i ^ 3 < n ^ 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  exact sylvester_schur_of_third_prime_count_bound n i (by omega) hi_half
    (primesBelow_succ_card_le_third hi) hlarge

lemma pow_mul_pow_fourth_lt_pow_of_fourth_lt_cube {n i : ℕ}
    (hi : 0 < i) (hin : i < n) (hlarge : i ^ 4 < n ^ 3) :
    i ^ i * n ^ (i / 4) < n ^ i := by
  let q := i / 4
  have hn_pos : 0 < n := lt_trans hi hin
  have hmod_lt : i % 4 < 4 := Nat.mod_lt i (by norm_num)
  have hdivmod : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
  have hi_pow_lt : i ^ i < n ^ (i - q) := by
    interval_cases hmod : i % 4
    · have hi_eq : i = 4 * q := by
        dsimp [q] at *
        omega
      have hq_pos : 0 < q := by omega
      calc
        i ^ i = (i ^ 4) ^ q := by
          rw [hi_eq, pow_mul]
        _ < (n ^ 3) ^ q := Nat.pow_lt_pow_left hlarge hq_pos.ne'
        _ = n ^ (3 * q) := by rw [pow_mul]
        _ = n ^ (i - q) := by
          congr 1
          omega
    · have hi_eq : i = 4 * q + 1 := by
        dsimp [q] at *
        omega
      have hfour_le : (i ^ 4) ^ q ≤ (n ^ 3) ^ q :=
        Nat.pow_le_pow_left hlarge.le q
      calc
        i ^ i = (i ^ 4) ^ q * i := by
          rw [hi_eq, pow_add, pow_mul, pow_one]
        _ ≤ (n ^ 3) ^ q * i := Nat.mul_le_mul_right _ hfour_le
        _ < (n ^ 3) ^ q * n :=
          Nat.mul_lt_mul_of_pos_left hin
            (Nat.pow_pos (a := n ^ 3) (n := q) (Nat.pow_pos (a := n) (n := 3) hn_pos))
        _ = n ^ (3 * q + 1) := by
          rw [← pow_mul, ← pow_succ]
        _ = n ^ (i - q) := by
          congr 1
          omega
    · have hi_eq : i = 4 * q + 2 := by
        dsimp [q] at *
        omega
      have hfour_le : (i ^ 4) ^ q ≤ (n ^ 3) ^ q :=
        Nat.pow_le_pow_left hlarge.le q
      have hsquare_lt : i ^ 2 < n ^ 2 :=
        Nat.pow_lt_pow_left hin (by norm_num)
      calc
        i ^ i = (i ^ 4) ^ q * i ^ 2 := by
          rw [hi_eq, pow_add, pow_mul]
        _ ≤ (n ^ 3) ^ q * i ^ 2 := Nat.mul_le_mul_right _ hfour_le
        _ < (n ^ 3) ^ q * n ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hsquare_lt
            (Nat.pow_pos (a := n ^ 3) (n := q) (Nat.pow_pos (a := n) (n := 3) hn_pos))
        _ = n ^ (3 * q + 2) := by
          rw [← pow_mul, ← pow_add]
        _ = n ^ (i - q) := by
          congr 1
          omega
    · have hi_eq : i = 4 * q + 3 := by
        dsimp [q] at *
        omega
      have hfour_le : (i ^ 4) ^ q ≤ (n ^ 3) ^ q :=
        Nat.pow_le_pow_left hlarge.le q
      have hcube_lt : i ^ 3 < n ^ 3 :=
        Nat.pow_lt_pow_left hin (by norm_num)
      calc
        i ^ i = (i ^ 4) ^ q * i ^ 3 := by
          rw [hi_eq, pow_add, pow_mul]
        _ ≤ (n ^ 3) ^ q * i ^ 3 := Nat.mul_le_mul_right _ hfour_le
        _ < (n ^ 3) ^ q * n ^ 3 :=
          Nat.mul_lt_mul_of_pos_left hcube_lt
            (Nat.pow_pos (a := n ^ 3) (n := q) (Nat.pow_pos (a := n) (n := 3) hn_pos))
        _ = n ^ (3 * q + 3) := by
          rw [← pow_mul, ← pow_add]
        _ = n ^ (i - q) := by
          congr 1
          omega
  calc
    i ^ i * n ^ (i / 4) = i ^ i * n ^ q := by rfl
    _ < n ^ (i - q) * n ^ q :=
      Nat.mul_lt_mul_of_pos_right hi_pow_lt (Nat.pow_pos (a := n) (n := q) hn_pos)
    _ = n ^ (i - q + q) := by rw [← pow_add]
    _ = n ^ i := by
      congr 1
      dsimp [q]
      omega

theorem sylvester_schur_of_fourth_prime_count_bound
    (n i : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2)
    (hr_count : (i + 1).primesBelow.card ≤ i / 4)
    (hlarge : i ^ 4 < n ^ 3) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  exact sylvester_schur_of_power_gap n i (i / 4) hi hi_half hr_count
    (pow_mul_pow_fourth_lt_pow_of_fourth_lt_cube (by omega) (by omega) hlarge)

theorem sylvester_schur_of_fourth_lt_cube
    (n i : ℕ) (hi : 2500 ≤ i) (hi_half : i ≤ n / 2)
    (hlarge : i ^ 4 < n ^ 3) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  exact sylvester_schur_of_fourth_prime_count_bound n i (by omega) hi_half
    (primesBelow_succ_card_le_fourth hi) hlarge

theorem sylvester_schur_of_index_ge_four_thousand_eight_hundred_forty
    (n i : ℕ) (hi_large : 4840 ≤ i) (hi_half : i ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  by_cases hcentral : 2 * n ≤ 5 * i
  · exact sylvester_schur_of_central_five_halves n i (by omega) hi_half hcentral
  · have hn_lower : 5 * i ≤ 2 * n := by omega
    by_cases htop : i ^ 4 < n ^ 3
    · exact sylvester_schur_of_fourth_lt_cube n i (by omega) hi_half htop
    · exact sylvester_schur_of_four_thirds_window n i hi_large hi_half hn_lower
        (Nat.le_of_not_gt htop)

private def shortRow (m limit : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (limit < lo)
  | n+1, lo, bits =>
    if limit < lo then true else
    let d := bits % 256
    let p := bits / 256 % 256
    decide (d < lo ∧ lo < p ∧ p.Prime ∧ p ∣ m+d) && shortRow m limit n p (bits / 65536)
private theorem shortRow_sound (m limit n lo bits : ℕ) (h : shortRow m limit n lo bits = true)
    (k : ℕ) (hl : lo ≤ k) (hu : k ≤ limit) :
    ∃ j p : ℕ, j ∈ Set.Ico m (m+k) ∧ p.Prime ∧ k < p ∧ p ∣ j := by
  induction n generalizing lo bits with
  | zero => simp only [shortRow, decide_eq_true_eq] at h; omega
  | succ n ih =>
    have hn : ¬ limit < lo := by omega
    simp only [shortRow, if_neg hn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, _, hp, hdiv⟩, tail⟩ := h
    by_cases hk : k < bits/256%256
    · exact ⟨m+bits%256,_,⟨by omega,by omega⟩,hp,hk,hdiv⟩
    · exact ih _ _ tail (by omega)
private def shortBits (m : ℕ) := 0x7f000000000083050700000000007f02050000000000971b1f0000000000a32829000000000000003d0000000000830a0b00000000003d02050000000000830c11000000000000003b00000000007f0a0d00000000008b171d000000000089161700000000008311130000000000000071000000000071010700000000008b1c25000000000071030b000000000000006d00000000006d0103000000000000006b000000000000003500000000006d0407000000000071090d00000000000000670000000000710b110000000000000065000000000067030500000000006d0a0b000000000067050700000000000000610000000000610103000000000071121300000000008b2d2f000000000071141f00000000007115170000000000670c0d00000083292f04050000000000000059000000000061090b0000000000711a1d00000000007f292b0000000000651011000000000059050700000000000000530000000000711f2900000000005302030000000000530305000000000000004f0000000000590b0d000000000053060b0000000000590d1300000000004f040500000000006d2325000000000000004900000000004901030000000000000047000000000049030700000000005914170000000000530f110000000000000043000000000049070b000000000049080d00000049090d010200000000004304070000000000591b1f000000000000003d00000000003d0105000000000000003b000000000053191d000000000049101300000000003d050700000000003d060b0000003d070b0103000000000000003500000000003d090d0000000000431011000000000035030500000000003504070000003505070103000000000000002f000000000043151700000000002f0205000000000035090b000000000000002b00000000002f0507000000000000002900000000002b030500000000002f080d0000000000350f1300000000000000250000000000250103000000000029060700000000002f0d1100000000002b0a0b00000029090b0102000000000000001f00000000001f0105000000000000001d00000000001f030700000000001d02030000000000250b0d00000000001d04050000001f070d0203000000000000001700000000001f090b00000000001702070000000000170305000000000000001300000000001301030000000000000011000000000011010200000000001304050000000000130507000000000000000d00000000000d0103000000000000000b00000000000d030500000000000b0203000b0305020301020000000000000007000000000007010300000000000000050000000000050102000000000000000300000000000000020000000000000000000000000000000000 >>> (64*m)
private theorem shortChecked : ∀ i : Fin 128, shortRow i.val (min (i.val-1) 48) 4 1 (shortBits i.val) = true := by decide +kernel

lemma sylvester_schur_interval_le_forty_eight {m k : ℕ} (hk : 0 < k) (hk48 : k ≤ 48)
    (hm : k < m) :
    ∃ j p : ℕ, j ∈ Set.Ico m (m + k) ∧ p.Prime ∧ k < p ∧ p ∣ j := by
  by_cases h1 : k=1
  · subst k; exact sylvester_schur_interval_one hm
  by_cases high : 128 ≤ m
  · have cert : ∀ i : Fin 49, 2 ≤ i.val →
        (128+i.val-1) ^ (i.val+1).primesBelow.card < Nat.fast_choose (128+i.val-1) i.val := by decide +kernel
    apply exists_large_prime_factor_of_choose_gt_pow_prime_count hk hm
    apply choose_inequality_of_ge_start (m₀:=128) hk (by omega) high
    rw [Nat.choose_eq_fast_choose]
    exact cert ⟨k,by omega⟩ (show 2 ≤ k by omega)
  · exact shortRow_sound _ _ _ _ _ (shortChecked ⟨m,by omega⟩) k hk
      (show k ≤ min (m-1) 48 from le_min (by omega) hk48)

lemma prime_dvd_choose_of_dvd_mem_interval
    {n i p j : ℕ} (hi_le_n : i ≤ n) (hp : p.Prime) (hip : i < p)
    (hj : j ∈ Set.Ico (n - i + 1) (n + 1)) (hpj : p ∣ j) :
    p ∣ Nat.choose n i := by
  have htop : n - i + 1 + i = n + 1 := by
    omega
  have hj_dvd : j ∣ (n - i + 1).ascFactorial i := by
    have hhi : j < n - i + 1 + i := by simpa [htop] using hj.2
    exact dvd_ascFactorial_of_mem hj.1 hhi
  have hchoose :
      (n - i + 1).ascFactorial i = i.factorial * Nat.choose n i := by
    simpa [Nat.sub_add_cancel hi_le_n] using
      (Nat.ascFactorial_eq_factorial_mul_choose (n - i) i)
  have hp_dvd_mul : p ∣ i.factorial * Nat.choose n i := by
    exact hpj.trans (hchoose ▸ hj_dvd)
  exact (hp.dvd_mul.mp hp_dvd_mul).resolve_left
    (prime_not_dvd_factorial_of_lt hp hip)

theorem sylvester_schur_of_index_le_forty_eight
    (n i : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2) (hi48 : i ≤ 48) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  have hi_pos : 0 < i := hi
  have hi_le_n : i ≤ n := le_trans hi_half (Nat.div_le_self n 2)
  have hm : i < n - i + 1 := by omega
  obtain ⟨j, p, hj, hp, hip, hpj⟩ :=
    sylvester_schur_interval_le_forty_eight hi_pos hi48 hm
  have htop : n - i + 1 + i = n + 1 := by
    omega
  have hj' : j ∈ Set.Ico (n - i + 1) (n + 1) := by
    simpa [htop] using hj
  exact ⟨p, hp, hip, prime_dvd_choose_of_dvd_mem_interval hi_le_n hp hip hj' hpj⟩

theorem sylvester_schur_of_prime_in_top_interval
    (n i : ℕ) (hi_half : i ≤ n / 2)
    (hprime : ∃ p : ℕ, p.Prime ∧ n - i < p ∧ p ≤ n) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  obtain ⟨p, hp, hnp, hpn⟩ := hprime
  have hi_le_n : i ≤ n := le_trans hi_half (Nat.div_le_self n 2)
  have hip : i < p := by omega
  have hp_mem : p ∈ Set.Ico (n - i + 1) (n + 1) := by
    constructor <;> omega
  exact ⟨p, hp, hip, prime_dvd_choose_of_dvd_mem_interval hi_le_n hp hip hp_mem dvd_rfl⟩

/- A finite prime-gap certificate for the small residual range. -/
private def smallFactorial : ℕ := 3983166922118810678205990336564718434224120605664143701183608768141905250787782877719783678679061484962365081537093035923501297045164325783140744700987694957532389158400858116442933576455898753759925348456032608650278150327110180834816760596303097286523605280428429436106445252981359910377930818774855112452474332249873412259136132368731917415053983296042291396691439150433279600306468690306707682489567387757087354859605042563344537364880212053587269055695748062646674865811939840510090971364835065252717494840800357338638708817635670004576509737845399272402043442156827044195038802613229625783142492845706197046207004041551342095347194089863859659283335973442255940429503528960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundedPrime (n : ℕ) : Bool :=
  if n ≤ 360 then decide n.Prime else decide (n ≤ 125000 ∧ n.Coprime smallFactorial)
private theorem boundedPrime_sound (n : ℕ) (h : boundedPrime n = true) : n.Prime := by
  unfold boundedPrime at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hn
    obtain ⟨hu, hc⟩ := of_decide_eq_true h
    have eqF : smallFactorial = Nat.factorial 360 := by decide +kernel
    rw [eqF] at hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hdn hdvd
    have hn' : n < 361*361 := by omega
    have ds : d ≤ 360 := hdn.trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hn'))
    have := Nat.eq_one_of_dvd_coprimes hc hdvd (Nat.dvd_factorial (by omega) ds)
    omega
private def GapCover (gap lo stop : ℕ) := ∀ n : ℕ, lo ≤ n → n < stop →
    ∃ p : ℕ, p.Prime ∧ n-gap < p ∧ p ≤ n
private def checkGaps (gap : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, _, stop => lo == stop
  | count+1, lo, bits, stop =>
    let p := bits%131072
    (decide (p ≤ lo) && boundedPrime p) && checkGaps gap count (p+gap) (bits/131072) stop
private theorem cover_of_check {g : ℕ} (k lo bits stop : ℕ)
    (h : checkGaps g k lo bits stop = true) : GapCover g lo stop := by
  induction k generalizing lo bits with
  | zero =>
    have e : lo=stop := beq_iff_eq.mp h
    intro n hn hi
    omega
  | succ k ih =>
    simp only [checkGaps,Bool.and_eq_true,decide_eq_true_eq] at h
    intro n hn hi
    let p := bits%131072
    by_cases early : n<p+g
    · have pp : p.Prime := boundedPrime_sound _ h.1.2
      have := pp.two_le
      have le : p ≤ lo := h.1.1
      exact ⟨p,pp,by omega,by omega⟩
    · exact ih _ _ h.2 n (by omega) hi
private theorem cover_join {g a b c : ℕ} (left : GapCover g a b) (right : GapCover g b c) : GapCover g a c := by
  intro n lo hi
  by_cases h : n<b
  · exact left n lo h
  · exact right n (by omega) hi

set_option maxRecDepth 8192 in
private theorem gaps_49_98 : GapCover 49 98 620 := cover_of_check 12 98 0x11d8082c03d601c100c88059c027a01150072802d401160061 620 rfl
lemma exists_prime_sub_49_le_of_le_600 (n : ℕ) (hlo : 98 ≤ n) (hhi : n ≤ 600) : ∃ p : ℕ, p.Prime ∧ n-49<p ∧ p≤n :=
  gaps_49_98 n hlo (by omega)
set_option maxRecDepth 8192 in
private theorem gaps_72_144 : GapCover 72 144 2365 := cover_of_check 32 144 0x47a822b410e2082903f081e7c0eae0713036681a140c9a060702df815dc0a5e04eb02548118c083603d701c780d1c060a02bd013b808cc03d601a500b08046c01a6008b 2365 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_2365 : GapCover 72 2365 4493 := cover_of_check 32 2365 0x8a2843f421761073081583fa41f460f5b078b83b6c1d360e5d070e837541b1a0d5506878331c19120c41060882f3c171a0b47058182b04150a0a3d04fa826b412ee0935 4493 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_4493 : GapCover 72 4493 6635 := cover_of_check 32 4493 0xcd18656c323618e50c4e86154303a17e90bd285d8c2e4616db0b4b859542c3615d70ac8855242a0a14bd0a3a850ec27e613af09b684c9c25be129709298483423a2118d 6635 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_6635 : GapCover 72 6635 8785 := cover_of_check 32 6635 0x11048870442fa21351077882c440d220290ff087e643ea21f1b0f6e87a543c9e1e0b0ee2876243a961d090e6487234389e1c090de286e0c36761af30d58869ac344619db 8785 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_8785 : GapCover 72 8785 10925 := cover_of_check 32 8785 0x15328a87453ae298f14a38a414517a2875141889fbc4f4e275f138c89b744d3e2659130a897644b2e254f128989334490a244d120588f2447062345118188af44522224f 10925 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_10925 : GapCover 72 10925 13039 := cover_of_check 32 10925 0x19538c98c643a31d518c88c52c620630bf183e8c0ec60022fc317c18bd5c5e222ecd17428b8fc5c1a2dc716c48b50c59fe2cb7163b8b0bc57d62ba915b78ac9c55c62a9d 13039 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_13039 : GapCover 72 13039 15193 := cover_of_check 32 13039 0x1d888eb34750e3a4b1d018e6fc730639411c808e31470fa38351bf98deac6efe373f1b7b8dabc6cd636231aee8d6646aa235171a698d22c688a340119e08cde4666a32ed 15193 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_15193 : GapCover 72 15193 17311 := cover_of_check 32 15193 0x21ab90c3c8596428921219081c837e417b209f903e4817a408720228fff47f7e3f7d1fa08fc347d923e871f2b8f8447b923d851e9f8f3dc796a3c711e148ef8c773e3b59 17311 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_17311 : GapCover 72 17311 19391 := cover_of_check 32 17311 0x25bb92cc495de4ab125359288c93ce49b524b9924f491ee48b9243c920c48fda47a523ae91c5c8daa468d2322918248b8e458f22aa9144c89b644a1222c9105c879e4393 19391 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_19391 : GapCover 72 19391 21563 := cover_of_check 32 19391 0x29f994eaca6c65323297594a94a4c2521b28e99463ca292511128649420ca08e500327dd93dd49e5a4ee927509397c9c3a4dd726ca935449a1e4ccd26499312c980e4bbf 21563 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_21563 : GapCover 72 21563 23675 := cover_of_check 32 21563 0x2e1996facb7465b672d9596bbcb5525a672d149678cb33e595d2c909637cb146585d2c0a95f44af12574d2b8995b54ad1e564d2b0795724ab0a553d2a7b952cca8e2543b 23675 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_23675 : GapCover 72 23675 25729 := cover_of_check 32 23675 0x321c98fd4c7666377319798ba4c55a62653113987c4c36a6179309c983d4c17e6079301b97fecbf7a5f7b2f9d97bf4bd765e8b2f249781cbb825d792ea397414b97e5c77 25729 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_25729 : GapCover 72 25729 27845 := cover_of_check 32 25729 0x363e9b0d4d80a6bbf35c49ad04d60a6ac1353d9a8f4d3ee69b534b89a4a4d1c2689f342c9a044cf9a679133ad99c64cda2669533269981ccb8a657d329c993c4c9566475 27845 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_27845 : GapCover 72 27845 29945 := cover_of_check 32 27845 0x3a589d1ace85a73e739cf9cd84e65672e3394d9c954e43271db38ca9c574e22a70cf38489c15ce01e6fcd37c29bcf4ddf66ebf37449b914dc066dc336bf9b4e4d9ea6cb3 29945 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_29945 : GapCover 72 29945 32045 := cover_of_check 32 29945 0x3e729f28cf8e67c373df89eeccf6ee7b353d769ea94f4be7a1b3cec9e64cf29679073c5f9e214f07a77f93bdc9ddc4ee6a76f13b5b9d9ccec6675eb3ad39d5acea4a74e7 32045 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_32045 : GapCover 72 32045 34069 := cover_of_check 32 32045 0x4266a1255089e841341eba0e3d06ba831b416aa0a4d04c2822540efa069d02be811d406ba023d009680153fe79fe1cfe867efb3f5d9f9f4fc8e7e053eea9f67cfac67d1d 34069 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_34069 : GapCover 72 34069 36139 := cover_of_check 32 34069 0x4671a327d18ba8c1d45eda2e4d16ae8b13456ba2a8d14be8a2344eda266d12c6892d4476a229510ce882143eea1e850eb687174367a1a1d0c9a860f42e6a161d0aa2850d 36139 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_36139 : GapCover 72 36139 38225 := cover_of_check 32 36139 0x4a84a530d292e944f4a09a4f75272e9355498fa4b5d253292574910a476d233a91674893a437d213690534806a3f251f068f3f477ba3ac51cd28e2546fba36d51ae28d29 38225 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_38225 : GapCover 72 38225 40313 := cover_of_check 32 38225 0x4e98a73c5395e9c674e11a6f7537429b594d8ba6b3d353a9a614d0da675d333699534c8ba633d310e98514c05a5f0d2efe97374b77a5aa52cca963d4afca573d2b1e954b 40313 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_40313 : GapCover 72 40313 42431 := cover_of_check 32 40313 0x52bba94ed49e6a4ad5234a908d47b6a39751aaa8c7d45aea2955126a881d438aa18750a0a8415417aa0795027a80353f8e9f894fa1a7bed3d669e6f4f19a77c53b529d61 42431 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_42431 : GapCover 72 42431 44489 := cover_of_check 32 42431 0x56c0ab5155a0aacd95649ab13d5812abc555c4aad355622aac95541aa8ed53faa9c154c5aa50d51faa8b55436aa0ad4fdaa7b153b5a9c8d4dbea699532ea98954bd2a5a9 44489 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_44489 : GapCover 72 44489 46595 := cover_of_check 32 44489 0x5addad5cd6a5ab4e55a4ead16d6826b3cb59c3acd156622b2d35945ac9256402b1bf58bfac5356222b0cf5846ac14d6036afd557cfabd5d5e26aed15747ab9355c0aadc3 46595 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_46595 : GapCover 72 46595 48695 := cover_of_check 32 46595 0x5ef7af6cd7ae2bd415e7faf2e57906bc415dfcaeec576dabb275d71aea8d74beba175ce8ae635728eb9035c5eae1d5705ab7ef5bd4addb56e6ab6ef5b59ada1d6c8eb5ff 48695 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_48695 : GapCover 72 48695 50743 := cover_of_check 32 48695 0x62f7b169d8abec51d627bb12ed88e6c4376200b0f4d872ac34f618bb0b558526c2536108b0735831ac1496081b02ed80fec03b5ff9afee57ef6bf395f7cafadd7cdebe27 50743 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_50743 : GapCover 72 50743 52855 := cover_of_check 32 50743 0x6717b379d9b3ecd676698b33a5994ecc616611b2f75973ecb59658bb2b659526ca4b6504b272d9312c941647cb22dd9102c83f6401b1f058efec7396378b1aa58ccac635 52855 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_52855 : GapCover 72 52855 54941 := cover_of_check 32 52855 0x6b2ab583dab8ed5916aa4b5435a98ad4936a25b503da792d38769a1b4bf5a58ed28b6923b47fda37ad1776897b439da156d06f6819b3fc59f52cf61678cb3bb59d4ece65 54941 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_54941 : GapCover 72 54941 57055 := cover_of_check 32 54941 0x6f4bb793dbc16ddcf6ecdb755dba1edcc76e42b70fdb7eedbb96db9b6cedb5eadac36d3eb68fdb3eed9b56cc0b64e5b1ead8ad6c39b60ddaff6d7b36bb5b5c9dadc2d69d 57055 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_57055 : GapCover 72 57055 59165 := cover_of_check 32 57055 0x736ab9a55ccaee61572e7b964dca96e5077269b923dc8aae42371f0b8e7dc6aee311716cb8a75c4b6e21970e8b8625c286e101705cb81edc06adff36fd5b7d9dbe3eded7 59165 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_59165 : GapCover 72 59165 61241 := cover_of_check 32 59165 0x7778bbaaddcceee2176fdbb6eddaf2ed3d767abb2b5d8deec2975febaf05d70aeb3f7580baae5d4e2ea2f74f3ba685d2bee917746dba24dd0a2e81b73ebb9e45ceaae717 61241 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_61241 : GapCover 72 61241 63271 := cover_of_check 32 61241 0x7b6fbda6deca6f60d7aedbd665eac6f5217a6fbd265e8aaf41379ebbcebde6eef3417982bcafde502f24178febc6dde2f6f13d7883bc2fde0eef02f77f4bbecddee2ef2f 63271 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_63271 : GapCover 72 63271 65285 := cover_of_check 32 63271 0x7f5ebf9d5fc5efdf37edbbf5bdfa62fcfb7e5abf1e5f86efbf37ddbbedd5f65efaed7d5ebe9edf486f9fd7cdcbe5ddf29ef9117c68be235f08ef80b7be9bde75eeaaf70f 65285 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_65285 : GapCover 72 65285 67345 := cover_of_check 32 65285 0x8364c1a360c8b060782e6c163e0a9305058265c126608a7040b81e1c0dfe068b02fd815fc0a0e047b01ff80e4c0606027700fd8060c01e60066fff17fd4bfdc5fe5efef5 67345 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_67345 : GapCover 72 67345 69389 := cover_of_check 32 67345 0x8762c3a3e1ca70e1786e8c369e1ac70d1b866ac32a618cf0c1f85f2c2ea616c30b2f857fc2ae614f70a3384fbc26de12f309338475c229e10bf082383edc1e660ea7070f 69389 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_69389 : GapCover 72 69389 71471 := cover_of_check 32 69389 0x8b73c5a962cbf16178aecc564e2a9f15098a62c52262893140189dec4e06267712f9895bc49fe247f11fd88dfc460e228f110b8864c420e20770ff787dac3dee1ea30f0d 71471 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_71471 : GapCover 72 71471 73531 := cover_of_check 32 71471 0x8f79c7aae3ce71e2b8ef2c76d63aef1d318e74c729638bb1c238df8c6ebe36df1b2d8d72c6a8634bf1a258cf6c66b632eb193f8c7ec62d630db18278bf7c5eb62ee3172f 73531 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_73531 : GapCover 72 73531 75613 := cover_of_check 32 73531 0x938ac9b5e4d1f2659930cc97464b1b254b928ac933e492f244f9203c8efe46ff2341917cc8ace44f7223990fbc86de42e7212b907ac82ce40f320378ffcc7ece3efb1f39 75613 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_75613 : GapCover 72 75613 77693 := cover_of_check 32 75613 0x979acbbee5d672e779717cb7ae5b772d739696cb3de597f2c779617cafb6575b2b6b9591cab7e55332a519507ca71e530729479483ca38e514b285d940ac9f7e4f47275b 77693 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_77693 : GapCover 72 77693 79771 := cover_of_check 32 77693 0x9ba9cdc466d9336859b2dcd84e6b9b35899aa6cd41e6987348d9a28cd026678f3381999eccbde655f3267990fcc7b6636731719894cc3ae615f306d9815cbfd65f832f79 79771 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_79771 : GapCover 72 79771 81911 := cover_of_check 32 79771 0x9fd7cfdb67e573ee59f50cf9967c3f3ddd9ecdcf55e7a2b3ccd9e43cf10e78033bc19dbccecf675eb3aad9d35ce8b673e339b59cb7ce4c671df38b39c35ce08e6fc33799 81911 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_81911 : GapCover 72 81911 83993 := cover_of_check 32 81911 0xa3e8d1e468e9f4707a367d1a668ca34615a2e7d16368a934507a260d1216888343fba1e1d0df68697430ba164d0a06847b41f5a0d7d059e823f40dda04cd01de806b3fed 83993 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_83993 : GapCover 72 83993 86071 := cover_of_check 32 83993 0xa7f7d3eb69f2b4f5da78ad3b3e9d174e49a709d37369b0b4d53a685d3346991b4c45a5ffd2ede96f74b39a57dd2ace94db4a35a4f7d269e92bf4927a473d228e90b74813 86071 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_86071 : GapCover 72 86071 88151 := cover_of_check 32 86071 0xac07d5f4eaf2f574fab8cd5b5ead2b564fab03d570eab07553faa7ed52dea8df542ba9f1d4e6ea6ab531da970d4a96a4cb5247a905d4736a31b5145a87ed4306a0f35035 88151 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_88151 : GapCover 72 88151 90161 := cover_of_check 32 88151 0xaff4d7ebebed75f23af6ed7a7ebcb35e47aeffd76debae75d37ae78d72e6b8f35c31adf7d6ec6b6d35b29ad70d6a66b4af5a0face5d665eb2b75913ac76d62c6b0e35841 90161 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_90161 : GapCover 72 90161 92251 := cover_of_check 32 90161 0xb409d9f3ecf136741b382d9b06cd0b663fb2fbd96cecad76529b274d9286c8bb641bb1edd8e66c6eb6333b177d8acec4d76223b0f3d8696c2d36127b07bd82c6c0d36025 92251 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_92251 : GapCover 72 92251 94363 := cover_of_check 32 92251 0xb829dc02edf8f6f7fb79cdbbf6dd8b6e83b721db816db7b6d7bb69cdb3ced98f6c91b627db03ed7976b83b5a0dabe6d5636a6bb511da786d333695bb495da38ed13b685b 94363 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_94363 : GapCover 72 94363 96365 := cover_of_check 32 94363 0xbc12ddfa6ef4f7761bb9dddc06ed737671bb17dd7aeeb477573ba99dd3bee953746bba1bdcfcee7637375b999dcbc6e5777281b924dc80ee3777195b8a9dc44ee1ab708f 96365 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_96365 : GapCover 72 96365 98461 := cover_of_check 32 96365 0xc02ae004eff977f83bfa8dfc26fd877e7fbf1cdf7c6fb5f7d73be97df39ef9437c5dbe0bdef66f7277b4fbd87deb4ef51f7a59bd0fde78ef33f7959bc96de39ef1477861 98461 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_98461 : GapCover 72 98461 100555 := cover_of_check 32 98461 0xc441e2107101787c9c3c6e1d270e1b86cbc341e18f70bf385b1c2b4e149f09d784a9c237e10c707eb83bbc1bbe0cbf05db82a5c12fe088703b78199c0a8e043701af809b 100555 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_100555 : GapCover 72 100555 102635 := cover_of_check 32 100555 0xc851e419f204b8fdfc7cee3d671e238ed7c747e392f1c078dcfc6c5e35171a138cc5c63ee30d717e78badc5b2e2cff15ff8abbc53ae28c713eb89cbc4c5e2557121b88c5 102635 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_102635 : GapCover 72 102635 104623 := cover_of_check 32 102635 0xcc33e607f2fc397bfcbbbe5ccf2def96bbcb3ae58b72bd395a3cab5e54af2a0f94c3ca40e50ef27ff93bdc9c5e4d17260792bbc944e491f240391b9c8b8e44b7222f90d3 104623 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_104623 : GapCover 72 104623 106663 := cover_of_check 32 104623 0xd02fe80bf400b9fc1cfbde7ccf3dd79eb3cf3be78c73be79dabceb2e74a73a0b9cc9ce40e70f737f79bbfcdbee6cf7362f9acfcd44e691f33ff99bbccbfe64e731eb98af 106663 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_106663 : GapCover 72 106663 108781 := cover_of_check 32 106663 0xd452ea1a75057a7f5d3d7e9df74e6fa6efd355e998f4c3ba5dfd2cbe95474a1fa4c7d23fe90f747eba3b9d1b8e8cef45e7a2afd139e88c743e3a1a9d0b5e848f41cfa0a7 108781 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_108781 : GapCover 72 108781 110849 := cover_of_check 32 108781 0xd85cec1df6063afedd7d3ebd7f5e2faef3d755eb99f5c63adebd6d1eb5df5a63acefd656eb1a75853abe5d5ceead575627aadfd54dea9575423a9d5d4d0ea5775237a8e1 110849 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_110849 : GapCover 72 110849 112973 := cover_of_check 32 110849 0xdc82ee2ff70efb833dc01edef76eebb72ddb75eda8f6cbfb623daf3ed67f6ad3b52fda7bed2bf68d3b425d9eeece5766a7b30dd96deca7f64afb211d8e6ec6376293b101 112973 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_112973 : GapCover 72 112973 115093 := cover_of_check 32 112973 0xe0a6f047781abc091e024f00077f73bf79df9befbcf7d87be7bdf1aef7c77b53bd6fde95ef38f7937bc55de09eef5f772bbb51dd84eeb3f750fba51dd0cee75f731fb947 115093 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_115093 : GapCover 72 115093 117125 := cover_of_check 32 115093 0xe49ef2407918bc883e421f1fef8f6fc771e3a2f1c2f8d8fc687e322f184f8ba3c591e2a7f144f89bbc495e228f103f8793c385e1a1f0c3f858fc28fe127f085f839fc187 117125 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_117125 : GapCover 72 117125 119179 := cover_of_check 32 117125 0xe8a1f43ffa17bd093e835f408f9fcbcfa3e7aef3c579dbbce9de730f38679be7cdade6b7f34b799cbcc9de62df304f979bcb8be5a4f2c1f9587ca8de529f282f938fc97f 119179 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_119179 : GapCover 72 119179 121223 := cover_of_check 32 119179 0xec9ff63e7b19fd891ec2bf604faf97d789eba0f5be7ad6fd66feb23f57ffab6fd581ea9cf543fa9a3d49bea29f507fa7b7d393e9a5f4c17a583d285e921f483fa397d18b 121223 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_121223 : GapCover 72 121223 123199 := cover_of_check 32 121223 0xf07bf82cfc0f3e031eff6f7e97bebfdf27ef73f7a97bccfde21eefdf76efbaefdd3dee82f7317b913dc41edfef6ef7b747db61ed92f6bafb547da67ed11f67bfb357d965 123199 rfl
set_option maxRecDepth 8192 in
private theorem gaps_72_123199 : GapCover 72 123199 125063 := cover_of_check 29 123199 0x1e83ff3fbf9ed7cf2fe763f38ff9b67cd23e64df308f973fcb2be559f293f93afc947e461f20df8f5fc71fe347f182f8affc4fbe239f0f9f86efc2f7e137 125063 rfl
lemma exists_prime_sub_72_le_of_le_125000 (n : ℕ) (hlo : 144 ≤ n) (hhi : n ≤ 125000) : ∃ p : ℕ, p.Prime ∧ n-72<p ∧ p≤n :=
  (cover_join (cover_join (cover_join (cover_join (cover_join gaps_72_144 (cover_join gaps_72_2365 gaps_72_4493)) (cover_join (cover_join gaps_72_6635 gaps_72_8785) (cover_join gaps_72_10925 gaps_72_13039))) (cover_join (cover_join (cover_join gaps_72_15193 gaps_72_17311) (cover_join gaps_72_19391 gaps_72_21563)) (cover_join (cover_join gaps_72_23675 gaps_72_25729) (cover_join gaps_72_27845 gaps_72_29945)))) (cover_join (cover_join (cover_join gaps_72_32045 (cover_join gaps_72_34069 gaps_72_36139)) (cover_join (cover_join gaps_72_38225 gaps_72_40313) (cover_join gaps_72_42431 gaps_72_44489))) (cover_join (cover_join (cover_join gaps_72_46595 gaps_72_48695) (cover_join gaps_72_50743 gaps_72_52855)) (cover_join (cover_join gaps_72_54941 gaps_72_57055) (cover_join gaps_72_59165 gaps_72_61241))))) (cover_join (cover_join (cover_join (cover_join gaps_72_63271 (cover_join gaps_72_65285 gaps_72_67345)) (cover_join (cover_join gaps_72_69389 gaps_72_71471) (cover_join gaps_72_73531 gaps_72_75613))) (cover_join (cover_join (cover_join gaps_72_77693 gaps_72_79771) (cover_join gaps_72_81911 gaps_72_83993)) (cover_join (cover_join gaps_72_86071 gaps_72_88151) (cover_join gaps_72_90161 gaps_72_92251)))) (cover_join (cover_join (cover_join gaps_72_94363 (cover_join gaps_72_96365 gaps_72_98461)) (cover_join (cover_join gaps_72_100555 gaps_72_102635) (cover_join gaps_72_104623 gaps_72_106663))) (cover_join (cover_join (cover_join gaps_72_108781 gaps_72_110849) (cover_join gaps_72_112973 gaps_72_115093)) (cover_join (cover_join gaps_72_117125 gaps_72_119179) (cover_join gaps_72_121223 gaps_72_123199)))))) n hlo (by omega)
lemma nat_le_600_of_sq_le_small {n i : ℕ} (hi49 : 49 ≤ i) (hi72 : i < 72)
    (hn_sq : n ^ 2 ≤ i ^ 3) : n ≤ 600 := by
  by_contra hnot
  have hn601 : 601 ≤ n := by omega
  have hn_sq_ge : 601 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn601 2
  have hi_le : i ^ 3 ≤ 71 ^ 3 := Nat.pow_le_pow_left (by omega : i ≤ 71) 3
  have hnum : 71 ^ 3 < 601 ^ 2 := by norm_num
  omega

lemma nat_le_125000_of_sq_le_index_lt_2500 {n i : ℕ} (hi2500 : i < 2500)
    (hn_sq : n ^ 2 ≤ i ^ 3) : n ≤ 125000 := by
  by_contra hnot
  have hn : 125001 ≤ n := by omega
  have hn_sq_ge : 125001 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  have hi_le : i ^ 3 ≤ 2499 ^ 3 := Nat.pow_le_pow_left (by omega : i ≤ 2499) 3
  have hnum : 2499 ^ 3 < 125001 ^ 2 := by norm_num
  omega

lemma nat_le_125000_of_cube_le_index_lt_4840 {n i : ℕ} (hi4840 : i < 4840)
    (hn_cube : n ^ 3 ≤ i ^ 4) : n ≤ 125000 := by
  by_contra hnot
  have hn : 125001 ≤ n := by omega
  have hn_cube_ge : 125001 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  have hi_le : i ^ 4 ≤ 4839 ^ 4 := Nat.pow_le_pow_left (by omega : i ≤ 4839) 4
  have hnum : 4839 ^ 4 < 125001 ^ 3 := by norm_num
  omega

theorem sylvester_schur_of_index_lt_four_thousand_eight_hundred_forty
    (n i : ℕ) (hi49 : 49 ≤ i) (hi_lt : i < 4840) (hi_half : i ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  by_cases hi72 : i < 72
  · by_cases hcube : i ^ 3 < n ^ 2
    · exact sylvester_schur_of_cube_lt_square n i hi49 hi_half hcube
    · have hn_sq : n ^ 2 ≤ i ^ 3 := Nat.le_of_not_gt hcube
      have hn_le : n ≤ 600 := nat_le_600_of_sq_le_small hi49 hi72 hn_sq
      obtain ⟨p, hp, hnp, hpn⟩ := exists_prime_sub_49_le_of_le_600 n (by omega) hn_le
      exact sylvester_schur_of_prime_in_top_interval n i hi_half ⟨p, hp, by omega, hpn⟩
  · have hi72le : 72 ≤ i := by omega
    by_cases hi2500 : i < 2500
    · by_cases hcube : i ^ 3 < n ^ 2
      · exact sylvester_schur_of_cube_lt_square n i hi49 hi_half hcube
      · have hn_sq : n ^ 2 ≤ i ^ 3 := Nat.le_of_not_gt hcube
        have hn_le : n ≤ 125000 := nat_le_125000_of_sq_le_index_lt_2500 hi2500 hn_sq
        obtain ⟨p, hp, hnp, hpn⟩ := exists_prime_sub_72_le_of_le_125000 n (by omega) hn_le
        exact sylvester_schur_of_prime_in_top_interval n i hi_half ⟨p, hp, by omega, hpn⟩
    · have hi2500le : 2500 ≤ i := by omega
      by_cases hfourth : i ^ 4 < n ^ 3
      · exact sylvester_schur_of_fourth_lt_cube n i hi2500le hi_half hfourth
      · have hn_cube : n ^ 3 ≤ i ^ 4 := Nat.le_of_not_gt hfourth
        have hn_le : n ≤ 125000 := nat_le_125000_of_cube_le_index_lt_4840 hi_lt hn_cube
        obtain ⟨p, hp, hnp, hpn⟩ := exists_prime_sub_72_le_of_le_125000 n (by omega) hn_le
        exact sylvester_schur_of_prime_in_top_interval n i hi_half ⟨p, hp, by omega, hpn⟩

theorem sylvester_schur
    (n i : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i := by
  by_cases hi48 : i ≤ 48
  · exact sylvester_schur_of_index_le_forty_eight n i hi hi_half hi48
  by_cases hi4840 : 4840 ≤ i
  · exact sylvester_schur_of_index_ge_four_thousand_eight_hundred_forty n i hi4840 hi_half
  exact sylvester_schur_of_index_lt_four_thousand_eight_hundred_forty n i
    (by omega) (by omega) hi_half

end Erdos699Formalization
namespace SharpBounds
private theorem product_bound : B21SylvesterSchurExactBound 1 := by
  intro k n _ hk hn
  obtain ⟨p,hp,hkp,hd⟩ := Erdos699Formalization.sylvester_schur (n+k) k hk (by omega)
  have hprod : p ∣ (n+1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨j,hj,hpj⟩ := Erdos699Formalization.exists_mem_Ico_dvd_of_prime_dvd_ascFactorial hp hprod
  obtain ⟨hl,hu⟩ := hj
  refine ⟨p,hp,hkp, dvd_trans hpj ?_⟩
  have h := Finset.dvd_prod_of_mem (fun i => n+i) (Finset.mem_Icc.mpr (show 1 ≤ j-n ∧ j-n ≤ k by omega))
  simpa only [Nat.add_sub_of_le (by omega : n ≤ j)] using h
end SharpBounds


namespace SharpBounds

/- Sylvester–Schur Prime-Factor Threshold: ω(∏_{i=1}^k (n + i)) ≥ π(k) + 1 for All n ≥ k ≥ C (`For all n >= k >= C, exists prime p > k dividing prod_{i=1}^k (n + i)  (exact C = 1)`). -/
/-- Sylvester–Schur Prime-Factor Threshold: ω(∏_{i=1}^k (n + i)) ≥ π(k) + 1 for All n ≥ k ≥ C (`For all n >= k >= C, exists prime p > k dividing prod_{i=1}^k (n + i)  (exact C = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (n k : ℕ), (C ≤ (k : ℝ)) → k ≤ n → ∃ p : ℕ, p.Prime ∧ k < p ∧ ∃ i ∈ Finset.Icc 1 k, p ∣ (n + i)

end SharpBounds
namespace SharpBounds
theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num,?_⟩
  intro n k hk hn
  obtain ⟨p,hp,hkp,hd⟩ := product_bound k n hk (by exact_mod_cast hk) hn
  exact ⟨p,hp,hkp,(hp.prime.dvd_finsetProd_iff _).mp hd⟩
end SharpBounds
#print axioms SharpBounds.target_bound

#print axioms SharpBounds.target_bound
