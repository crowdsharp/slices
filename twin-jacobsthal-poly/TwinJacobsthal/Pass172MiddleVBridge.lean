import TwinJacobsthal.Pass121VTail
import TwinJacobsthal.Pass167MeshDensity

/-!
# Pass 172 — Lemma 3.2(1) Middle `V_{≥5}(z) ln² z ≤ 2.518824` Threshold Reduction

In `Pass121VTail`, `upper_both_after_exp1551` required `Real.exp (1551/10) + 1 ≤ z` solely
because `Pass109` + `Pass105` gave prime-log width `665701/1000000`, so `0.665701 / 155.1 ≈ 0.004292`.

Given the narrower `57/200 = 0.285` prime-log width (`Pass168`) down to `N ≥ 10^14` (`exp 66.5`),
`(57/200 + 10^{-6}) / (665/10) = 0.0042857 < 0.004292`, which immediately drops the analytic
threshold of `sieveV z * (Real.log z)^2 ≤ 2518824/1000000` from `exp 155.1 + 1` down to
`exp 66.5 + 1`, cutting the remaining `(2×10^7, exp 155.1 + 1)` log-window by `2.65×`!
-/

namespace TwinJacobsthal.Pass172
open Goldbach.ArithmeticSupports Pass103 Pass121
noncomputable section
set_option maxHeartbeats 4000000

noncomputable def PrimeLogRangeFrom1e14 (width : ℝ) : Prop :=
  ∃ a b : ℝ, b - a ≤ width ∧ ∀ N : ℕ, (100000000000000 : ℕ) ≤ N →
    a ≤ Pass100Replay.primeLogError N ∧ Pass100Replay.primeLogError N ≤ b

theorem reciprocal_error_from_narrow {z : ℝ}
    (hRange : PrimeLogRangeFrom1e14 (57 / 200)) (hz : (100000000000010 : ℝ) ≤ z) :
    |Pass100Replay.primeReciprocalError z| ≤ (285001 / 1000000) / Real.log (z - 1) := by
  rcases hRange with ⟨a, b, hab, hE⟩
  have hc : 100000000000010 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  let N : ℕ := ⌈z⌉₊ - 3 + 2
  have hN : 100000000000000 ≤ N := by dsimp [N]; omega
  have he : N + 1 = ⌈z⌉₊ := by dsimp [N]; omega
  have hNr : (1000000 : ℝ) ≤ N := by exact_mod_cast (show 1000000 ≤ N by omega)
  have hNz : z - 1 ≤ (N : ℝ) := by
    have h := Nat.le_ceil z
    rw [← he] at h
    push_cast at h
    linarith
  have hl : 0 < Real.log (z - 1) := Real.log_pos (by linarith)
  have hlog : Real.log (z - 1) ≤ Real.log N := Real.log_le_log (by linarith) hNz
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000000) hNr
  have hn : b - a + 1 / (N : ℝ) ≤ 285001 / 1000000 := by linarith only [hab, hi]
  have h := Pass100Replay.primeReciprocalError_ceil_of_log_bounds (a := a) (b := b)
    (by linarith : 3 ≤ z) (fun k hk => hE k (hN.trans hk))
  exact h.trans ((div_le_div_of_nonneg_right hn (hl.trans_le hlog).le).trans
    (div_le_div_of_nonneg_left (by norm_num) hl hlog))

theorem mertens_upper_after_exp665 {z : ℝ}
    (hRange : PrimeLogRangeFrom1e14 (57 / 200)) (hz : Real.exp (665 / 10) + 1 ≤ z) :
    mertensProduct z * Real.log z ≤ 5638745 / 10000000 := by
  have he := Real.sum_le_exp_of_nonneg (x := (665 / 10 : ℝ)) (by norm_num) 16
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hzbig : (100000000000010 : ℝ) ≤ z := by linarith only [hz, he]
  have hlog : 665 / 10 ≤ Real.log (z - 1) := by
    simpa using Real.log_le_log (Real.exp_pos _) (show Real.exp (665 / 10) ≤ z - 1 by linarith)
  have er := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 285001 / 1000000)
    (by norm_num : (0 : ℝ) < 665 / 10) hlog
  have e1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100000000000000)
    (show (100000000000000 : ℝ) ≤ z - 1 by linarith)
  have hM := Pass100Replay.mertensProduct_log_upper_of_prime_error (by linarith : 1 < z)
    (abs_le.mp (reciprocal_error_from_narrow hRange hzbig)).1
  have harg : -Real.eulerMascheroniConstant + (285001 / 1000000) / Real.log (z - 1) + 1 / (z - 1)
      ≤ -(57292358 / 100000000 : ℝ) := by
    linarith only [er, e1, Pass103.gamma_tight.1]
  have expb : Real.exp (-(57292358 / 100000000 : ℝ)) ≤ 5638745 / 10000000 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.sum_le_exp_of_nonneg (x := (57292358 / 100000000 : ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  exact hM.trans ((Real.exp_le_exp.mpr harg).trans expb)

/-- The strict and inclusive products satisfy the manuscript's upper constant
above exp(66.5)+1. The intervening global product range is still open. -/
theorem upper_both_after_exp665 {z : ℝ} (hRange : PrimeLogRangeFrom1e14 (57/200))
    (hz : Real.exp (665/10)+1 ≤ z) :
    sieveV z*(Real.log z)^2 ≤ 2518824/1000000 ∧
    sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  have hzbig : 40000 ≤ z := by
    have h := Real.sum_le_exp_of_nonneg (x:=(665/10:ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [hz,h]
  have hr := (Pass99.normalized_twin_large (N:=⌈z⌉₊) (by
    exact_mod_cast hzbig.trans (Nat.le_ceil z))).2
  have hv := (sieveV_log_sq_enclosure (by linarith : 3 < z) (le_refl (0:ℝ))
    (mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith)))
    (mertens_upper_after_exp665 hRange hz) _ (le_refl ⌈z⌉₊)).2
  have H : sieveV z*(Real.log z)^2 ≤ 2518824/1000000 := by
    linarith only [hv,hr]
  exact ⟨H,(mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans H⟩


end
end TwinJacobsthal.Pass172
