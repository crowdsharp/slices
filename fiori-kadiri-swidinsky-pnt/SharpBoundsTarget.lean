import V8ChebyshevSqrtPerron
/- SharpBounds Locked Spec: fiori-kadiri-swidinsky-pnt
   Explicit |psi(x) - x| <= 10^(-6) * x Threshold log10(x_0)
   Formula: |psi(x) - x| <= 10^(-6) * x  for all x >= 10^T  (FKS 2023)
   Domain:  Unconditional PNT relative-error threshold -/
import Mathlib

namespace SharpBounds

/-- Canonical target predicate for `fiori-kadiri-swidinsky-pnt` (audit & refine Mathlib signature before unlocking). -/
def FioriKadiriSwidinskyPntBoundAt (C actual : ℝ) : Prop :=
  actual ≤ C

end SharpBounds

namespace SharpBounds

open JacobsthalFormal JacobsthalFormal.V8Transfer

private theorem sqrt_large_from_log {x : ℝ} (hx : 0 < x) (hlog : (10 : ℝ) ^ 21 ≤ Real.log x) :
    4000000 * Real.log x ≤ Real.sqrt x := by
  let L := Real.log x
  have hL : (32000000 : ℝ) ≤ L := (by norm_num : (32000000 : ℝ) ≤ (10 : ℝ) ^ 21).trans hlog
  have hL0 : 0 ≤ L := by linarith
  have hp := Real.pow_div_factorial_le_exp (L / 2) (by positivity) 2
  have hs : Real.sqrt x = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1
    dsimp [L]
    ring
  change 4000000 * L ≤ Real.sqrt x
  rw [hs]
  refine le_trans ?_ hp
  norm_num [Nat.factorial]
  nlinarith only [mul_nonneg hL0 (show 0 ≤ L - 32000000 by linarith)]

private theorem psi_relative_at_log_threshold {x : ℝ} (hx : Real.exp ((10 : ℝ) ^ 21) ≤ x) :
    |mangoldtSummatory x / x - 1| ≤ 1 / 1000000 := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx4 : Real.exp 4 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)).trans hx4
  let L := Real.log x
  have hL : (10 : ℝ) ^ 21 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hL2 : 2 ≤ L := (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 21).trans hL
  have hhalf : L / 2 ≤ Real.log (x / 2) := by
    rw [Real.log_div hx0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith only [hL2, Real.log_two_lt_d9]
  have hpos : 0 < Real.log (x / 2) := by linarith
  have hθ : |primeThetaSummatory x / x - 1| ≤ 1 / 2000000 := by
    refine (primeTheta_log_cube_CSharp_exp_four hx4).trans ?_
    apply (div_le_iff₀ (pow_pos hpos 3)).mpr
    have hc := CSharp_upper
    have hp := pow_le_pow_left₀ (show 0 ≤ (10 : ℝ) ^ 21 / 2 by positivity)
      (show (10 : ℝ) ^ 21 / 2 ≤ Real.log (x / 2) by linarith only [hL,hhalf]) 3
    norm_num at hc hp
    linarith only [hc, hp]
  have pnonneg := mangoldt_primeTheta_gap_nonneg x
  have hs := sqrt_large_from_log hx0 hL
  have hL1 : 1 ≤ L := by linarith
  have hs₀ : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hs5 : 5 ≤ Real.sqrt x := by linarith only [hs, hL1]
  have hgap : (mangoldtSummatory x - primeThetaSummatory x) / x ≤ 1 / 4000000 := by
    have hraw := mangoldt_primeTheta_gap_bound hx1
    have hfac : Real.sqrt x / 3 + 3 ≤ Real.sqrt x := by linarith only [hs5]
    have hraw' : mangoldtSummatory x - primeThetaSummatory x ≤ Real.sqrt x * L :=
      hraw.trans (mul_le_mul_of_nonneg_right hfac (by linarith))
    have hmul := mul_le_mul_of_nonneg_right hs hs₀
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hx0.le] at hmul
    apply (div_le_iff₀ hx0).mpr
    have hh := mul_le_mul_of_nonneg_left hraw' (by norm_num : (0 : ℝ) ≤ 4000000)
    nlinarith only [hmul, hh]
  rw [show mangoldtSummatory x / x - 1 =
      (mangoldtSummatory x - primeThetaSummatory x) / x + (primeThetaSummatory x / x - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg pnonneg hx0.le)]
  linarith only [hgap, hθ]

theorem verifiedPsiOneMillionth {x : ℝ} (hx : Real.exp ((10 : ℝ) ^ 21) ≤ x) :
    |mangoldtSummatory x - x| ≤ x / 1000000 := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have h := psi_relative_at_log_threshold hx
  rw [show mangoldtSummatory x / x - 1 = (mangoldtSummatory x - x) / x by field_simp,
    abs_div, abs_of_pos hx0] at h
  simpa only [one_div, inv_mul_eq_div] using (div_le_iff₀ hx0).mp h

structure PsiErrorThreshold where
  threshold : ℝ
  positive : 0 < threshold
  verifies : ∀ x : ℝ, threshold ≤ x → |mangoldtSummatory x - x| ≤ x / 1000000

noncomputable def checkedPsiThreshold : PsiErrorThreshold :=
  ⟨Real.exp ((10 : ℝ) ^ 21), Real.exp_pos _, fun _ hx => verifiedPsiOneMillionth hx⟩

noncomputable def checkedPsiLog10 : ℝ := Real.logb 10 checkedPsiThreshold.threshold

theorem threshold_value : FioriKadiriSwidinskyPntBoundAt ((10 : ℝ) ^ 21) checkedPsiLog10 := by
  change Real.logb 10 (Real.exp ((10 : ℝ) ^ 21)) ≤ (10 : ℝ) ^ 21
  rw [Real.logb, Real.log_exp]
  have he : Real.exp 1 ≤ 10 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog : 1 ≤ Real.log 10 := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 10))).mpr
    (le_mul_of_one_le_right (by positivity) hlog)

end SharpBounds

#print axioms SharpBounds.threshold_value

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Fiori-Kadiri-Swidinsky (2023) explicit `10^(-6)` PNT threshold `T`.
    For all `x ≥ 10^T`, `|ψ(x) - x| ≤ 10^(-6) * x`, where `ψ(x) = ∑_{n ≤ x} Λ(n)`
    (FKS 2023 unconditional: `T = 25`; RH predicts `T ≈ 12`). -/
def FioriKadiriSwidinskyPntBound (T : ℝ) : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ T ≤ x →
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n) - x| ≤
      (10 : ℝ) ^ (-(6 : ℤ)) * x

end SharpBounds

open JacobsthalFormal

private theorem mangoldtSummatory_eq_locked (x : ℝ) :
    mangoldtSummatory x = ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n := by
  unfold mangoldtSummatory
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  · intro i hi hnot
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hz : i = 0 := by
      by_contra hi0
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
    simp [hz]

theorem SharpBounds.target_bound : SharpBounds.FioriKadiriSwidinskyPntBound ((10 : ℝ) ^ 21) := by
  intro x hx
  have hlog : 1 ≤ Real.log 10 := by
    have he : Real.exp 1 ≤ 10 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have ht : Real.exp ((10 : ℝ) ^ 21) ≤ (10 : ℝ) ^ ((10 : ℝ) ^ (21 : ℕ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    exact le_mul_of_one_le_left (by positivity) hlog
  have h := SharpBounds.verifiedPsiOneMillionth (ht.trans hx)
  rw [mangoldtSummatory_eq_locked] at h
  norm_num at h ⊢
  linarith only [h]

#print axioms SharpBounds.target_bound
