import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

set_option maxHeartbeats 4000000

namespace SharpBounds

/-- Stage-3 LPF composite-reciprocal wheel telescoping constant `C` (`W = 210`, `φ(210) = 48`,
    sharp infimum `C = -16 / 35 = -0.457142857...`) from Wheeled Mertens-Selberg Denominators
    (2027 Paper 1, Theorem 3.4). -/
def LpfTelescopingStage3Bound (C : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∏ r ∈ (Finset.Icc 1 209).filter (fun r => Nat.Coprime r 210),
      (1 - (2 : ℝ) / ((210 * k + r : ℕ) : ℝ))) ≤
      Real.rpow (((210 * k + 211 : ℕ) : ℝ) / ((210 * k + 1 : ℕ) : ℝ)) C

end SharpBounds

open scoped BigOperators

private theorem logRatio_estimates {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2) := by
  rcases hu.eq_or_lt with rfl | hu0
  · norm_num
  let F (v : ℝ) := Real.log (1 + v) - Real.log (1 - v)
  have hF (v : ℝ) (hv : v ∈ Set.Icc 0 u) : HasDerivAt F (2 / (1 - v ^ 2)) v := by
    have hp : 0 < 1 + v := by linarith [hv.1]
    have hm : 0 < 1 - v := by linarith [hv.2]
    have hs : 1 - v ^ 2 ≠ 0 := by
      rw [show 1 - v^2 = (1 + v) * (1 - v) by ring]
      exact mul_ne_zero hp.ne' hm.ne'
    convert (((hasDerivAt_id v).const_add 1).log hp.ne').sub
      (((hasDerivAt_id v).const_sub 1).log hm.ne') using 1
    · funext t
      rfl
    · simp only [id_eq]
      field_simp [hp.ne', hm.ne', hs] <;> ring
  have hcont : ContinuousOn F (Set.Icc 0 u) := fun v hv => (hF v hv).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (Set.Ioo 0 u) :=
    fun v hv => (hF v ⟨hv.1.le, hv.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope F hu0 hcont hdiff
  have hz : F 0 = 0 := by simp [F]
  rw [(hF v ⟨hv.1.le, hv.2.le⟩).deriv, hz, sub_zero, sub_zero] at he
  have he' : F u = (2 / (1 - v ^ 2)) * u := ((eq_div_iff hu0.ne').mp he).symm
  have hvSq : v ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hv.1.le hv.2.le 2
  have huSq : u ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hu1) (show 0 < 1 + u by positivity)]
  have hvDen : 0 < 1 - v ^ 2 := by linarith
  have hl : (2 : ℝ) ≤ 2 / (1 - v ^ 2) := by
    apply (le_div_iff₀ hvDen).mpr
    nlinarith [sq_nonneg v]
  have hr : 2 / (1 - v ^ 2) ≤ 2 / (1 - u ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hlog : Real.log ((1 + u) / (1 - u)) = F u :=
    Real.log_div (by positivity) (by linarith)
  rw [hlog, he']
  exact ⟨mul_le_mul_of_nonneg_right hl hu0.le,
    (mul_le_mul_of_nonneg_right hr hu0.le).trans_eq (by ring)⟩

private theorem wheelFactor_log {t : ℝ} (ht : 2 < t) :
    Real.log (1 - 2 / t) ≤ -(2 / (t - 1)) := by
  let u := 1 / (t - 1)
  have hu : 0 ≤ u := div_nonneg (by norm_num) (by linarith)
  have hu1 : u < 1 := by dsimp [u]; apply (div_lt_iff₀ (by linarith)).mpr; linarith
  have he : (1 + u) / (1 - u) = (1 - 2 / t)⁻¹ := by
    rw [show 1 - 2 / t = (t - 2) / t by field_simp [show t ≠ 0 by linarith], inv_div]
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    dsimp [u]
    field_simp [show t - 1 ≠ 0 by linarith]
    <;> ring
  have h := (logRatio_estimates hu hu1).1
  rw [he, Real.log_inv] at h
  simp only [u, div_eq_mul_inv, one_mul] at h ⊢
  linarith only [h]

private theorem reciprocal_tangent {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    2 / m - x / m^2 ≤ 1 / x := by
  have hs := sq_nonneg (x - m)
  rw [show 2 / m - x / m^2 = (2 * m - x) / m^2 by field_simp [hm.ne'] <;> ring]
  apply (div_le_div_iff₀ (pow_pos hm 2) hx).mpr
  nlinarith only [hs]

private theorem wheel_large (S : Finset ℕ) {t W : ℝ} (ht : 3 ≤ t) (hW : 0 < W)
    (hcenter : (∑ r ∈ S, (r : ℝ)) = (S.card : ℝ) * (W / 2))
    (hsize : (W / 2)^2 ≤ 2 * (t + W / 2 + 1)) :
    (∏ r ∈ S, (1 - (2 : ℝ) / (t + r))) ≤
       ((t + W + 1) / (t + 1)) ^ (-(2 * (S.card : ℝ) / W)) := by
  let M := t + W / 2 + 1
  let a := W / 2
  let u := a / M
  let m := t + W / 2 - 1
  have hM : 0 < M := by dsimp [M]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have haM : a < M := by dsimp [a, M]; linarith
  have hm : 0 < m := by dsimp [m]; linarith
  have hu : 0 ≤ u := div_nonneg ha.le hM.le
  have hu1 : u < 1 := (div_lt_one₀ hM).mpr haM
  have hRatio : 0 < (t + W + 1) / (t + 1) := div_pos (by linarith) (by linarith)
  have hsum := Finset.sum_le_sum (s := S) (fun r _ =>
    reciprocal_tangent (x := t + (r : ℝ) - 1) (m := m) (by have := Nat.cast_nonneg (α := ℝ) r; linarith) hm)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcenter] at hsum
  have hrec : (S.card : ℝ) / m ≤ ∑ r ∈ S, 1 / (t + (r : ℝ) - 1) := by
    convert hsum using 1
    field_simp [hm.ne']
    dsimp [m]
    ring
  have hslot (r : ℕ) : 0 < 1 - (2 : ℝ) / (t + r) := by
    have := Nat.cast_nonneg (α := ℝ) r
    exact sub_pos.mpr ((div_lt_one₀ (by linarith)).mpr (by linarith))
  have hlogs := Finset.sum_le_sum (s := S) (fun r _ => wheelFactor_log
    (t := t + (r : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) r; linarith))
  have hlogs' : (∑ r ∈ S, Real.log (1 - (2 : ℝ) / (t + r))) ≤ -2 * ((S.card : ℝ) / m) := by
    apply hlogs.trans
    calc
      _ = -2 * (∑ r ∈ S, 1 / (t + (r : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hrec (by norm_num)
  have hEq : (1 + u) / (1 - u) = (t + W + 1) / (t + 1) := by
    dsimp [u]
    have hden : M - a ≠ 0 := by linarith
    field_simp [hM.ne', hden, show t + 1 ≠ 0 by linarith]
    dsimp [M, a]
    ring
  have hU := (logRatio_estimates hu hu1).2
  rw [hEq] at hU
  have hden : 0 < M^2 - a^2 := by nlinarith [mul_pos (sub_pos.mpr haM) (add_pos hM ha)]
  have hRatioLog : Real.log ((t + W + 1) / (t + 1)) ≤ W / m := by
    refine hU.trans ?_
    have he : 2 * u / (1 - u^2) = W * M / (M^2 - a^2) := by
      dsimp [u]
      field_simp [hM.ne', hden.ne']
      dsimp [a]
      ring
    rw [he]
    apply (div_le_div_iff₀ hden hm).mpr
    have hMm : m = M - 2 := by dsimp [m, M]; ring
    rw [hMm]
    change a^2 ≤ 2 * M at hsize
    have hh : M * (M - 2) ≤ M^2 - a^2 := by nlinarith only [hsize]
    nlinarith only [mul_le_mul_of_nonneg_left hh hW.le]
  apply (Real.log_le_log_iff (Finset.prod_pos (fun r _ => hslot r)) (Real.rpow_pos_of_pos hRatio _)).mp
  rw [Real.log_prod (fun r _ => (hslot r).ne'), Real.log_rpow hRatio]
  apply hlogs'.trans
  have hs := mul_le_mul_of_nonpos_left hRatioLog (show -(2 * (S.card : ℝ) / W) ≤ 0 from neg_nonpos.mpr (by positivity))
  convert hs using 1
  field_simp [hW.ne'] <;> ring

private theorem wheel_finite (S : Finset ℕ) {t W i j : ℕ} (ht : 3 ≤ t) (hj : 0 < j)
    (hc : ((∏ r ∈ S, (t + r - 2)) ^ j) * (t + W + 1) ^ i ≤
      ((∏ r ∈ S, (t + r)) ^ j) * (t + 1) ^ i) :
    (∏ r ∈ S, (1 - (2 : ℝ) / ((t + r : ℕ) : ℝ))) ≤
       (((t + W + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) ^ (-(i : ℝ) / j) := by
  let P := ∏ r ∈ S, (1 - (2 : ℝ) / ((t + r : ℕ) : ℝ))
  let R := (((t + W + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ))
  let A : ℕ := ∏ r ∈ S, (t + r - 2)
  let B : ℕ := ∏ r ∈ S, (t + r)
  have ht0 : 0 < t := by omega
  have hR : 0 < R := by dsimp [R]; positivity
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hP : P = (A : ℝ) / (B : ℝ) := by
    dsimp only [A, B, P]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro r _
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp [show (t : ℝ) + r ≠ 0 by positivity]
    <;> ring
  have hc' : A ^ j * (t + W + 1) ^ i ≤ B ^ j * (t + 1) ^ i := hc
  have hcR : ((A : ℝ) ^ j) * (((t + W + 1 : ℕ) : ℝ) ^ i) ≤
      ((B : ℝ) ^ j) * (((t + 1 : ℕ) : ℝ) ^ i) := by exact_mod_cast hc'
  have hd' : 0 < B := Finset.prod_pos (fun r _ => by omega)
  have hd : 0 < (B : ℝ) := by exact_mod_cast hd'
  have hPj : P ^ j * R ^ i ≤ 1 := by
    rw [hP, show R = _ by rfl, div_pow, div_pow, div_mul_div_comm]
    exact (div_le_one (mul_pos (pow_pos hd _) (by positivity))).mpr hcR
  change P ≤ R ^ (-(i : ℝ) / j)
  apply le_of_pow_le_pow_left₀ hj.ne' (Real.rpow_nonneg hR.le _)
  have he := Real.rpow_mul hR.le (-(i : ℝ) / j) (j : ℝ)
  rw [show (-(i : ℝ) / j) * (j : ℝ) = -(i : ℝ) by field_simp [hjR], Real.rpow_natCast] at he
  rw [← he, Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [← one_div]
  exact (le_div_iff₀ (pow_pos hR _)).mpr hPj

private def residues : Finset ℕ := (Finset.Icc 1 209).filter (fun r => Nat.Coprime r 210)

private theorem residue_card : residues.card = 48 := by decide +kernel

private theorem residue_sum : (∑ r ∈ residues, r) = 5040 := by decide +kernel

private theorem finite_certificate (k : ℕ) (hk : 1 ≤ k) (hcut : k < 26) :
    (∏ r ∈ residues, (210 * k + r - 2)) ^ 35 * (210 * k + 211) ^ 16 ≤
      (∏ r ∈ residues, (210 * k + r)) ^ 35 * (210 * k + 1) ^ 16 := by
  interval_cases k <;> decide +kernel

theorem SharpBounds.target_bound : SharpBounds.LpfTelescopingStage3Bound (-16 / 35 : ℝ) := by
  intro k hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hcut : k < 26
  · exact wheel_finite residues (t := 210 * k) (W := 210) (i := 16) (j := 35)
      (by omega) (by decide) (by convert finite_certificate k hk hcut using 1 <;> omega)
  · have hkLarge : (26 : ℝ) ≤ k := by exact_mod_cast (show 26 ≤ k by omega)
    have hsum : (∑ r ∈ residues, (r : ℝ)) = (residues.card : ℝ) * (210 / 2) := by
      rw [← Nat.cast_sum, residue_card, residue_sum]
      norm_num
    have ht : (3 : ℝ) ≤ 210 * (k : ℝ) := by linarith
    have hsize : ((210 : ℝ) / 2)^2 ≤ 2 * (210 * (k : ℝ) + 210 / 2 + 1) := by
      norm_num
      linarith only [hkLarge]
    have h := wheel_large residues ht (show (0 : ℝ) < 210 by norm_num) hsum hsize
    rw [residue_card] at h
    norm_num [residues] at h ⊢
    simpa only [add_assoc, show (210 : ℝ) + 1 = 211 by norm_num] using h

#print axioms SharpBounds.target_bound
