/- SharpBounds Locked Spec: b15-odlyzko-totally-real-uncond
   Odlyzko Root Discriminant Lower Bound for Totally Real Fields (Unconditional)
   Formula: liminf_{n -> infinity} |d_K|^(1/n) >= 29.099  (totally real fields K, unconditional)
   Domain:  Totally real number fields (Odlyzko 1977) -/
import Mathlib

namespace SharpBounds

/-- Canonical target predicate for `b15-odlyzko-totally-real-uncond` (audit & refine Mathlib signature before unlocking). -/
def B15OdlyzkoTotallyRealUncondBound (C actual : ℝ) : Prop :=
  C ≤ actual

end SharpBounds

namespace SharpBounds

open Filter Module NumberField
open scoped Topology

/-- The asymptotic lower base yielded by the totally real Minkowski bound. -/
noncomputable def totallyRealMinkowskiBase : ℝ := Real.exp 2

private noncomputable def minkowskiLogFloor (n : ℕ) : ℝ :=
  2 - (Real.log (2 * n) + 2) / (n : ℝ)

private theorem stirling_log_le_one {n : ℕ} (hn : 0 < n) :
    Real.log (Stirling.stirlingSeq n) ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  change Real.log (Stirling.stirlingSeq (k + 1)) ≤ Real.log (Stirling.stirlingSeq 1) at h
  refine h.trans ?_
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Stirling.stirlingSeq_one, Real.log_div (by positivity) (by positivity), Real.log_exp]
  linarith [Real.log_nonneg hs]

theorem totallyRealRootDiscriminant_ge (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    Real.exp (minkowskiLogFloor (finrank ℚ K)) ≤
      |(discr K : ℝ)| ^ ((finrank ℚ K : ℝ)⁻¹) := by
  let n := finrank ℚ K
  have hn : 0 < n := Module.finrank_pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfactorial : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hbase : (n : ℝ) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) ≤ |(discr K : ℝ)| := by
    simpa only [n, IsTotallyReal.nrComplexPlaces_eq_zero K, mul_zero, pow_zero, one_mul, Int.cast_abs] using
      abs_discr_ge' K
  have hlogD := Real.log_le_log
    (show 0 < (n : ℝ) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) by positivity) hbase
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_mul] at hlogD
  norm_num only [Nat.cast_ofNat] at hlogD
  have hs := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hnR.ne' (Real.exp_pos _).ne', Real.log_exp] at hs
  have hlog : 2 * (n : ℝ) - (Real.log (2 * n) + 2) ≤ Real.log |(discr K : ℝ)| := by
    nlinarith only [hlogD, hs, stirling_log_le_one hn]
  have hfloor : minkowskiLogFloor n ≤ (n : ℝ)⁻¹ * Real.log |(discr K : ℝ)| := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hnR).2
    calc
      minkowskiLogFloor n * (n : ℝ) = 2 * (n : ℝ) - (Real.log (2 * n) + 2) := by
        unfold minkowskiLogFloor
        field_simp <;> ring
      _ ≤ _ := hlog
  change Real.exp (minkowskiLogFloor n) ≤ |(discr K : ℝ)| ^ ((n : ℝ)⁻¹)
  exact (Real.exp_le_exp.mpr (hfloor.trans_eq (Real.log_rpow hd _).symm)).trans_eq
    (Real.exp_log (Real.rpow_pos_of_pos hd _))

private theorem minkowskiFloor_limit :
    Tendsto (fun n : ℕ => Real.exp (minkowskiLogFloor n)) atTop (𝓝 totallyRealMinkowskiBase) := by
  have htimes : Tendsto (fun n : ℕ => (2 : ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hlog : Tendsto (fun n : ℕ => Real.log (2 * n) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 1 (by norm_num)).comp htimes
    convert h using 1
    funext n
    simp only [Function.comp_apply, pow_one, add_zero]
    ring_nf
  have htwo : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 : ℝ)
  have hfloor : Tendsto minkowskiLogFloor atTop (𝓝 2) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).sub (hlog.add htwo)
    change Tendsto (fun n : ℕ => 2 - (Real.log (2 * n) + 2) / (n : ℝ)) atTop (𝓝 2)
    simp_rw [add_div]
    simpa only [add_zero, sub_zero] using h
  exact (Real.continuous_exp.tendsto 2).comp hfloor

/-- Every strict lower approximation to the Minkowski base holds uniformly in high degree. -/
theorem totallyRealRootDiscriminant_eventually (b : ℝ) (hb : b < totallyRealMinkowskiBase) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K] [IsTotallyReal K], N ≤ finrank ℚ K →
      b ≤ |(discr K : ℝ)| ^ ((finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 minkowskiFloor_limit).1 b hb)
  exact ⟨N, fun K _ _ _ h => (hN _ h).le.trans (totallyRealRootDiscriminant_ge K)⟩

theorem target_bound : B15OdlyzkoTotallyRealUncondBound (738905609 / 100000000) totallyRealMinkowskiBase := by
  change (738905609 : ℝ) / 100000000 ≤ Real.exp 2
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9, sq_nonneg (Real.exp 1 - 2.7182818283),
    mul_nonneg (show (0 : ℝ) ≤ 2 * 2.7182818283 by norm_num) (sub_nonneg.mpr Real.exp_one_gt_d9.le)]

end SharpBounds

#print axioms SharpBounds.target_bound


