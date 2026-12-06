import JacobsthalFormal.MertensWeightedConstantIdentificationV224
import JacobsthalFormal.CertifiedFastLogarithm
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Certified numerical enclosure for the weighted Mertens constant
E_w = D = -gamma - sum_p log(p)/(p(p-1)), combining fixed-point H_1024 Euler
bounds, Pass 138's 47-prime rational logarithm table, and an odd-prime
step-telescoping tail bound inside the pure 109-module NatInterval closure. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 600000
namespace JacobsthalFormal
open JacobsthalLean Filter Set
open scoped BigOperators Topology

def harmonicAccEval (start : ℕ) : ℕ → NIV → Option NIV
  | 0, v => some v
  | count+1, v => do
    let f ← NIV.frac 1 (start+1)
    harmonicAccEval (start+1) count (NIV.add v f)

noncomputable section

theorem encloses_harmonicAccEval {start count : ℕ} {v out : NIV}
    (hv : Encloses v (harmonic start : ℝ))
    (hev : harmonicAccEval start count v = some out) :
    Encloses out (harmonic (start + count) : ℝ) := by
  induction count generalizing start v with
  | zero =>
    simp only [harmonicAccEval, Option.some.injEq] at hev
    subst out
    simpa using hv
  | succ count ih =>
    simp only [harmonicAccEval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    rcases hev with ⟨f, hf, he⟩
    have hnext : Encloses (NIV.add v f) (harmonic (start + 1) : ℝ) := by
      have h := encloses_add hv (encloses_frac hf)
      rw [harmonic_succ]
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using h
    have h := ih hnext he
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private def logTrapErr (x : ℝ) : ℝ := (x - 1/x)/2 - Real.log x

private theorem log_le_trap {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ (x - 1/x)/2 := by
  have hd : ∀ y ≥ (1:ℝ), HasDerivAt logTrapErr ((y - 1)^2 / (2 * y^2)) y := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hi := (hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) hy0.ne'
    have h := (((hasDerivAt_id y).sub hi).div_const 2).sub ((hasDerivAt_id y).log hy0.ne')
    convert h using 1
    · funext z
      rfl
    · simp only [id_eq, zero_mul, one_mul, zero_sub]
      field_simp [hy0.ne'] <;> ring
  have hmono : MonotoneOn logTrapErr (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun y => (y - 1)^2 / (2 * y^2)) (convex_Ici 1)
    · intro y hy; exact (hd y hy).continuousAt.continuousWithinAt
    · intro y hy; exact (hd y (mem_of_mem_of_subset hy interior_subset)).hasDerivWithinAt
    · intro y _; positivity
  have h := hmono (show (1:ℝ) ∈ Ici 1 by simp) hx hx
  norm_num [logTrapErr] at h
  simpa only [one_div] using h

def eulerMidSeq (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n - 1 / (2 * n)

theorem eulerMidSeq_le_euler (n : ℕ) : eulerMidSeq n ≤ Real.eulerMascheroniConstant := by
  have hmono : Monotone eulerMidSeq := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases hz : k = 0
    · subst k; norm_num [eulerMidSeq, harmonic_succ, harmonic_zero]
    have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hk1 : (0:ℝ) < k + 1 := by positivity
    have hl := log_le_trap ((le_div_iff₀ hk).mpr (by linarith : 1 * (k:ℝ) ≤ (k:ℝ)+1))
    rw [Real.log_div hk1.ne' hk.ne',
      show (((k:ℝ)+1)/k - 1/(((k:ℝ)+1)/k))/2 = 1/((k:ℝ)+1) + 1/(2*k) - 1/(2*((k:ℝ)+1)) by
        field_simp<;> ring] at hl
    unfold eulerMidSeq
    rw [harmonic_succ]
    push_cast
    simp only [one_div] at hl ⊢
    linarith
  have htend : Tendsto eulerMidSeq atTop (𝓝 Real.eulerMascheroniConstant) := by
    have ht : Tendsto (fun k : ℕ => 1 / (2 * (k:ℝ))) atTop (𝓝 0) := by
      have hi : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero, zero_mul, div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm] using
        hi.const_mul (1/2:ℝ)
    unfold eulerMidSeq
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub ht
  exact hmono.ge_of_tendsto htend n

end

def eulerSeq1024Eval : Option NIV := do
  let h ← harmonicAccEval 0 1024 (NIV.ofNat 0)
  let l := NIV.mul (NIV.ofNat 10) certifiedLogTwo
  NIV.subChecked h l

def eulerMid1024Eval : Option NIV := do
  let s ← eulerSeq1024Eval
  let f ← NIV.frac 1 2048
  NIV.subChecked s f

set_option maxHeartbeats 16000000 in
theorem eulerSeq1024_upper_check :
    eulerSeq1024Eval.any (fun r => decide (r.hi < 577710000000000000)) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem eulerMid1024_lower_check :
    eulerMid1024Eval.any (fun r => decide (577215000000000000 < r.lo)) = true := by
  decide +kernel

noncomputable section

theorem encloses_eulerSeq1024Eval {out : NIV} (hev : eulerSeq1024Eval = some out) :
    Encloses out ((harmonic 1024 : ℝ) - Real.log 1024) := by
  unfold eulerSeq1024Eval at hev
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
  rcases hev with ⟨h, hh, hout⟩
  have hh' := encloses_harmonicAccEval
    (show Encloses (NIV.ofNat 0) (harmonic 0 : ℝ) by simpa using encloses_ofNat 0) hh
  simp only [Nat.zero_add] at hh'
  have hl' := encloses_mul (encloses_ofNat 10) certifiedLogTwo_sound
  have hlog : (10:ℝ) * Real.log 2 = Real.log 1024 := by
    symm; convert Real.log_pow (2:ℝ) 10 using 1 <;> norm_num
  norm_num only [Nat.cast_ofNat] at hl'
  rw [hlog] at hl'
  exact encloses_sub hh' hl' hout

theorem eulerMascheroni_bounds_pure :
    (577215/1000000:ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < (577710/1000000:ℝ) := by
  constructor
  · have hc := eulerMid1024_lower_check
    cases he : eulerMid1024Eval with
    | none => simp [he] at hc
    | some v =>
      have hv : 577215000000000000 < v.lo := by simpa [he] using hc
      have hr : (577215000000000000:ℝ) < (v.lo:ℝ) := by exact_mod_cast hv
      unfold eulerMid1024Eval at he
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      rcases he with ⟨s, hs, f, hf, hout⟩
      have hmid := encloses_sub (encloses_eulerSeq1024Eval hs) (encloses_frac hf) hout
      norm_num only [Nat.cast_one, Nat.cast_ofNat] at hmid
      have hh := hmid.1
      change (v.lo : ℝ) ≤ ((harmonic 1024 : ℝ) - Real.log 1024 - 1/2048) * 1000000000000000000 at hh
      have hlt : (577215/1000000:ℝ) < eulerMidSeq 1024 := by
        unfold eulerMidSeq
        simp only [Nat.cast_ofNat, show (2:ℝ) * 1024 = 2048 by norm_num]
        linarith only [hh, hr]
      exact hlt.trans_le (eulerMidSeq_le_euler 1024)
  · have hc := eulerSeq1024_upper_check
    cases he : eulerSeq1024Eval with
    | none => simp [he] at hc
    | some v =>
      have hv : v.hi < 577710000000000000 := by simpa [he] using hc
      have hr : (v.hi:ℝ) < (577710000000000000:ℝ) := by exact_mod_cast hv
      have hh := (encloses_eulerSeq1024Eval he).2
      change ((harmonic 1024 : ℝ) - Real.log 1024) * 1000000000000000000 ≤ (v.hi : ℝ) at hh
      have hγ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
      change Real.eulerMascheroniConstant < (harmonic 1024 : ℝ) - Real.log (1024:ℝ) at hγ
      linarith

/-- Certified rational lower bound on sum_{p <= 47} log(p)/(p(p-1)). -/
theorem primePowerCorrection47_lower : (736619/1000000:ℝ) ≤ primePowerCorrection 47 := by
  have hsum : (∑ p ∈ primePowerUpperPrimes,
      ((primePowerLogLower p : ℚ) : ℝ) / ((p:ℝ) * ((p:ℝ) - 1))) ≤ primePowerCorrection 47 := by
    unfold primePowerCorrection
    norm_num only [show 47 + 1 = 48 from rfl]
    rw [primePowerUpperPrimes_complete]
    apply Finset.sum_le_sum
    intro p hp
    have hpR : (1:ℝ) ≤ p := by exact_mod_cast (primePowerUpperPrimes_valid p hp).1.one_lt.le
    exact div_le_div_of_nonneg_right (primePowerLogLower_le hp)
      (mul_nonneg (by linarith) (by linarith))
  have hq : (736619/1000000:ℚ) ≤
      ∑ p ∈ primePowerUpperPrimes, primePowerLogLower p / ((p:ℚ) * ((p:ℚ) - 1)) := by
    decide +kernel
  have hr : (736619/1000000:ℝ) ≤
      ∑ p ∈ primePowerUpperPrimes, ((primePowerLogLower p : ℚ) : ℝ) / ((p:ℝ) * ((p:ℝ) - 1)) := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using hh
  exact hr.trans hsum

theorem primePowerCorrection47_upper_refined : primePowerCorrection 47 ≤ (736621/1000000:ℝ) := by
  have hsum : primePowerCorrection 47 ≤
      ∑ p ∈ primePowerUpperPrimes,
        ((primePowerLogLower p + 1/1000000 : ℚ) : ℝ) / ((p:ℝ) * ((p:ℝ) - 1)) := by
    unfold primePowerCorrection
    norm_num only [show 47 + 1 = 48 from rfl]
    rw [primePowerUpperPrimes_complete]
    apply Finset.sum_le_sum
    intro p hp
    have hpR : (1:ℝ) ≤ p := by exact_mod_cast (primePowerUpperPrimes_valid p hp).1.one_lt.le
    exact div_le_div_of_nonneg_right (primePowerLogUpper_ge hp)
      (mul_nonneg (by linarith) (by linarith))
  have hq : (∑ p ∈ primePowerUpperPrimes,
      (primePowerLogLower p + 1/1000000) / ((p:ℚ) * ((p:ℚ) - 1))) ≤ (736621/1000000:ℚ) := by
    decide +kernel
  have hr : (∑ p ∈ primePowerUpperPrimes,
      ((primePowerLogLower p + 1/1000000 : ℚ) : ℝ) / ((p:ℝ) * ((p:ℝ) - 1))) ≤ (736621/1000000:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add] using hh
  exact hsum.trans hr

private def oddPrimeTailStep (m : ℕ) : ℝ :=
  if m % 2 = 1 then (Real.log (m:ℝ) + 49/47) / (2 * (m:ℝ))
  else (Real.log ((m - 1 : ℕ) : ℝ) + 49/47) / (2 * ((m - 1 : ℕ) : ℝ))

private theorem oddPrimeTailStep_nonneg {m : ℕ} (hm : 47 ≤ m) : 0 ≤ oddPrimeTailStep m := by
  unfold oddPrimeTailStep
  split_ifs with hodd
  · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact div_nonneg (add_nonneg (Real.log_nonneg hm1) (by norm_num)) (by positivity)
  · have hm1 : (1:ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
    exact div_nonneg (add_nonneg (Real.log_nonneg hm1) (by norm_num)) (by positivity)

private theorem mertensWeightedCorrection_le_oddStep {m : ℕ} (hm : 47 ≤ m) :
    mertensWeightedCorrection (m + 1) ≤ oddPrimeTailStep m - oddPrimeTailStep (m + 1) := by
  by_cases hodd : m % 2 = 1
  · have heven : (m + 1) % 2 ≠ 1 := by omega
    have hnotp : ¬ (m + 1).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h2 | ho <;> omega
    have hcorr0 : mertensWeightedCorrection (m + 1) = 0 := by
      simp [mertensWeightedCorrection, hnotp]
    have hstep_eq : oddPrimeTailStep (m + 1) = oddPrimeTailStep m := by
      simp [oddPrimeTailStep, hodd, heven]
    rw [hcorr0, hstep_eq, sub_self]
  · have hm48 : 48 ≤ m := by omega
    have hm1_odd : (m + 1) % 2 = 1 := by omega
    let a : ℝ := ((m - 1 : ℕ) : ℝ)
    have ha47 : (47:ℝ) ≤ a := by dsimp [a]; exact_mod_cast (show 47 ≤ m - 1 by omega)
    have ha0 : 0 < a := by linarith
    have hm1_cast : ((m + 1 : ℕ) : ℝ) = a + 2 := by
      dsimp [a]; rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast<;> ring
    have hcorr_le : mertensWeightedCorrection (m + 1) ≤ Real.log (a + 2) / ((a + 2) * (a + 1)) := by
      unfold mertensWeightedCorrection
      split_ifs with hp
      · rw [hm1_cast, show a + 2 - 1 = a + 1 by ring]
      · exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    have hden_le : Real.log (a + 2) / ((a + 2) * (a + 1)) ≤ Real.log (a + 2) / ((a + 2) * a) :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) (by nlinarith)
    have hlog_diff : (a + 2) * (Real.log (a + 2) - Real.log a) ≤ 98 / 47 := by
      have hl := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < a + 2) ha0)
      rw [Real.log_div (by linarith) ha0.ne', show (a + 2) / a - 1 = 2 / a by field_simp<;> ring] at hl
      have hm_l := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ a + 2)
      have h4a : 4 / a ≤ 4 / 47 := div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 47) ha47
      have hexp : (a + 2) * (2 / a) = 2 + 4 / a := by field_simp [ha0.ne']<;> ring
      linarith
    have htel : Real.log (a + 2) / ((a + 2) * a) ≤
        (Real.log a + 49/47) / (2 * a) - (Real.log (a + 2) + 49/47) / (2 * (a + 2)) := by
      have hden_pos : 0 < 2 * a * (a + 2) := by positivity
      rw [show (Real.log a + 49/47) / (2 * a) - (Real.log (a + 2) + 49/47) / (2 * (a + 2)) =
          ((a + 2) * Real.log a - a * Real.log (a + 2) + 98/47) / (2 * a * (a + 2)) by
        field_simp [ha0.ne', (show a + 2 ≠ 0 by linarith)]<;> ring,
        show Real.log (a + 2) / ((a + 2) * a) = (2 * Real.log (a + 2)) / (2 * a * (a + 2)) by
        field_simp [ha0.ne', (show a + 2 ≠ 0 by linarith)]<;> ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
    have hstep_diff : oddPrimeTailStep m - oddPrimeTailStep (m + 1) =
        (Real.log a + 49/47) / (2 * a) - (Real.log (a + 2) + 49/47) / (2 * (a + 2)) := by
      simp only [oddPrimeTailStep, if_neg hodd, if_pos hm1_odd, hm1_cast]
      rfl
    rw [hstep_diff]
    exact hcorr_le.trans (hden_le.trans htel)

private theorem oddPrimeTailStep_telescope (N : ℕ) :
    (∑ k ∈ Finset.range N, (oddPrimeTailStep (k + 47) - oddPrimeTailStep (k + 48))) =
      oddPrimeTailStep 47 - oddPrimeTailStep (N + 47) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show N + 1 + 47 = N + 48 by omega]
    ring

/-- Odd-prime telescoping bound on the infinite prime tail above 47 (< 0.0521,
improving Stirling's 0.1098 tail by more than 2x). -/
theorem mertensWeightedCorrection_tail47_upper :
    (∑' k : ℕ, mertensWeightedCorrection (k + 48)) ≤ (521/10000:ℝ) := by
  have h47 : oddPrimeTailStep 47 ≤ (521/10000:ℝ) := by
    have hl47 := primePowerUpperLog47_bounds.2
    have hmod : (47 : ℕ) % 2 = 1 := by norm_num
    norm_num only [oddPrimeTailStep, hmod, if_true, Nat.cast_ofNat]
    linarith only [hl47]
  apply Real.tsum_le_of_sum_range_le (fun k => mertensWeightedCorrection_nonneg (k + 48))
  intro N
  calc
    (∑ k ∈ Finset.range N, mertensWeightedCorrection (k + 48)) ≤
        ∑ k ∈ Finset.range N, (oddPrimeTailStep (k + 47) - oddPrimeTailStep (k + 48)) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [show k + 47 + 1 = k + 48 by omega] using
        mertensWeightedCorrection_le_oddStep (by omega : 47 ≤ k + 47)
    _ = oddPrimeTailStep 47 - oddPrimeTailStep (N + 47) := oddPrimeTailStep_telescope N
    _ ≤ oddPrimeTailStep 47 := by linarith [oddPrimeTailStep_nonneg (by omega : 47 ≤ N + 47)]
    _ ≤ (521/10000:ℝ) := h47

/-- Certified rational bracket for the series-defined weighted Mertens constant E_w. -/
theorem mertensWeightedConstant_bounds :
    -(13665/10000:ℝ) < mertensWeightedConstant ∧
      mertensWeightedConstant < -(13138/10000:ℝ) := by
  have hsplit := mertensWeightedCorrection_summable.sum_add_tsum_nat_add 48
  have hpref : (∑ p ∈ Finset.range 48, mertensWeightedCorrection p) = primePowerCorrection 47 := by
    simpa using mertensWeightedCorrection_prefix 47
  rw [hpref] at hsplit
  have htail_nn : 0 ≤ ∑' k : ℕ, mertensWeightedCorrection (k + 48) :=
    tsum_nonneg (fun k => mertensWeightedCorrection_nonneg (k + 48))
  have htail_hi := mertensWeightedCorrection_tail47_upper
  have hq_lo := primePowerCorrection47_lower
  have hq_hi := primePowerCorrection47_upper_refined
  have hγ := eulerMascheroni_bounds_pure
  unfold mertensWeightedConstant
  rw [← hsplit]
  constructor <;> linarith

/-- Via Pass 129 (D = E_w), the unsmoothed weighted Mertens limit D satisfies
the identical certified numerical bracket. -/
theorem mertensWeightedAnalyticConstant_bounds :
    -(13665/10000:ℝ) < mertensWeightedAnalyticConstant ∧
      mertensWeightedAnalyticConstant < -(13138/10000:ℝ) := by
  simpa only [mertensWeightedAnalyticConstant_eq_seriesConstant] using
    mertensWeightedConstant_bounds

end
end JacobsthalFormal
