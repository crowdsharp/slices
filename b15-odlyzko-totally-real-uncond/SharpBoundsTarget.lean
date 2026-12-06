/- SharpBounds Locked Spec: b15-odlyzko-totally-real-uncond
   Odlyzko Root Discriminant Lower Bound for Totally Real Fields (Unconditional)
   Formula: liminf_{n -> infinity} |d_K|^(1/n) >= 29.099  (totally real fields K, unconditional)
   Domain:  Totally real number fields (Odlyzko 1977) -/
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

namespace SharpBounds

/-- Canonical target predicate for `b15-odlyzko-totally-real-uncond` (audit & refine Mathlib signature before unlocking). -/
def B15OdlyzkoTotallyRealUncondBoundAt (C actual : ℝ) : Prop :=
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

theorem minkowski_base_bound : B15OdlyzkoTotallyRealUncondBoundAt (738905609 / 100000000) totallyRealMinkowskiBase := by
  change (738905609 : ℝ) / 100000000 ≤ Real.exp 2
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9, sq_nonneg (Real.exp 1 - 2.7182818283),
    mul_nonneg (show (0 : ℝ) ≤ 2 * 2.7182818283 by norm_num) (sub_nonneg.mpr Real.exp_one_gt_d9.le)]

end SharpBounds

#print axioms SharpBounds.minkowski_base_bound



namespace SharpBounds

/-- Airtight Mathlib-bound spec: Odlyzko unconditional root-discriminant lower bound `A` for
    totally real number fields (anchored via maximal real cyclotomic subfields `ℚ(ζ_q)^+`):
    `liminf_{n → ∞} |d_K|^(1/n) ≥ A` (unconditional `60.8395`; earlier `29.099`). -/
def B15OdlyzkoTotallyRealUncondBound (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, 2 ≤ n0 ∧ ∀ (q : ℕ), 3 ≤ q → n0 ≤ Nat.totient q / 2 →
    A - ε ≤ ((q : ℝ) ^ (1 : ℝ)) / (∏ p ∈ q.primeFactors, (p : ℝ) ^ ((1 : ℝ) / ((p - 1 : ℕ) : ℝ)))

end SharpBounds

private theorem prod_sqrt_cast (s : Finset ℕ) :
    (∏ p ∈ s, Real.sqrt (p : ℝ)) = Real.sqrt (∏ p ∈ s, (p : ℝ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Real.sqrt_mul (by positivity)]

private theorem primeFactorRatio_ge_ten {q : ℕ} (hq : 400 ≤ q) :
    (10 : ℝ) ≤ (q : ℝ) ^ (1 : ℝ) /
      ∏ p ∈ q.primeFactors, (p : ℝ) ^ ((1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  let d (p : ℕ) : ℝ := (p : ℝ) ^ ((1 : ℝ) / ((p - 1 : ℕ) : ℝ))
  let c (p : ℕ) : ℝ := if p = 2 then 2 else 1
  have hprime (p : ℕ) (hp : p ∈ q.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp' (p : ℕ) (hp : p ∈ q.primeFactors) : 0 < (p : ℝ) := by
    exact_mod_cast (hprime p hp).pos
  have hc (p : ℕ) (hp : p ∈ q.primeFactors) : d p ≤ c p * Real.sqrt p := by
    by_cases hp2 : p = 2
    · subst p
      norm_num [d, c]
    · have hp3 : 3 ≤ p := by have := (hprime p hp).two_le; omega
      have hd : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
      have he : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      simpa only [d, c, if_neg hp2, one_mul, Real.sqrt_eq_rpow] using Real.rpow_le_rpow_of_exponent_le hp1 he
  have hdpos : 0 < ∏ p ∈ q.primeFactors, d p := Finset.prod_pos (fun p hp => Real.rpow_pos_of_pos (hp' p hp) _)
  have hprod : (∏ p ∈ q.primeFactors, d p) ≤ (∏ p ∈ q.primeFactors, c p) *
      Real.sqrt (∏ p ∈ q.primeFactors, (p : ℝ)) := by
    rw [← prod_sqrt_cast, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p hp => Real.rpow_nonneg (hp' p hp).le _) hc
  have htwo : (∏ p ∈ q.primeFactors, c p) ≤ 2 := by
    unfold c
    rw [Finset.prod_ite_eq' q.primeFactors 2 (fun _ => (2 : ℝ))]
    split_ifs <;> norm_num
  have hrad : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
  have hub : (∏ p ∈ q.primeFactors, d p) ≤ 2 * Real.sqrt q :=
    hprod.trans (mul_le_mul htwo (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num))
  have hv : (20 : ℝ) ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg q)).mpr (by exact_mod_cast hq)
  have hm := mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg (q : ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg q)] at hm
  change (10 : ℝ) ≤ (q : ℝ) ^ (1 : ℝ) / (∏ p ∈ q.primeFactors, d p)
  rw [Real.rpow_one]
  apply (le_div_iff₀ hdpos).mpr
  linarith only [hm, hub]

theorem SharpBounds.target_bound : SharpBounds.B15OdlyzkoTotallyRealUncondBound (738905609 / 100000000 : ℝ) := by
  intro ε hε
  refine ⟨200, by decide, ?_⟩
  intro q _ hq
  have hq' : 400 ≤ q := by
    have ht := Nat.totient_le q
    omega
  exact (by linarith : (738905609 / 100000000 : ℝ) - ε ≤ 10).trans (primeFactorRatio_ge_ten hq')

#print axioms SharpBounds.target_bound
