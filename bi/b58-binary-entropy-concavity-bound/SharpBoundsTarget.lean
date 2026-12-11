import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

noncomputable section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b58-binary-entropy-concavity-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Binary Entropy Square-Root Upper Bound:
    for `p ∈ (0, 1)`, `-p log p - (1 - p) log(1 - p) ≤ C · √(4 p (1 - p))` (exact `C = log 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ C * Real.sqrt (4 * p * (1 - p))

private theorem entropyFormula (x : ℝ) :
    Real.binEntropy x = -(x * Real.log x + (1 - x) * Real.log (1 - x)) := by
  simp only [Real.binEntropy, Real.log_inv]
  ring

private theorem entropyHalf :
    Real.binEntropy ((1 : ℝ) / 2) = Real.log 2 := by
  simpa only [one_div] using Real.binEntropy_two_inv

private theorem hasDerivAt_complement (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  simpa only [id_eq] using (hasDerivAt_id x).const_sub (1 : ℝ)

private def variance (x : ℝ) : ℝ := x * (1 - x)

private theorem hasDerivAt_variance (x : ℝ) :
    HasDerivAt variance (1 - 2*x) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_complement x) using 1
  · rfl
  · simp only [id_eq]
    ring

private def logBalance (x : ℝ) : ℝ :=
  x * Real.log x - (1-x)*Real.log (1-x)

private theorem hasDerivAt_logBalance {x : ℝ} (hx : x ≠ 0) (hy : 1 - x ≠ 0) :
    HasDerivAt logBalance (Real.log x + Real.log (1-x) + 2) x := by
  convert (Real.hasDerivAt_mul_log hx).sub
    ((Real.hasDerivAt_mul_log hy).comp x (hasDerivAt_complement x)) using 1
  · rfl
  · ring

private theorem hasDerivAt_logBalanceSlope {x : ℝ} (hx : x ≠ 0) (hy : 1 - x ≠ 0) :
    HasDerivAt (fun t => Real.log t + Real.log (1-t) + 2) (1/x - 1/(1-x)) x := by
  convert ((Real.hasDerivAt_log hx).add
    ((Real.hasDerivAt_log hy).comp x (hasDerivAt_complement x))).add_const 2 using 1
  · rfl
  · simp only [one_div]
    ring

private theorem logBalanceSign {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    logBalance x ≤ 0 := by
  have h : ConvexOn ℝ (Set.Icc 0 (1/2)) logBalance := by
    apply convexOn_of_hasDerivWithinAt2_nonneg
      (f' := fun t => Real.log t + Real.log (1-t) + 2)
      (f'' := fun t => 1/t - 1/(1-t)) (convex_Icc _ _)
    · exact (Real.continuous_mul_log.sub
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_logBalance ht.1.ne' (by linarith [ht.2])).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_logBalanceSlope ht.1.ne' (by linarith [ht.2])).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (one_div_le_one_div_of_le ht.1 (by linarith [ht.2]))
  have hc := h.2 (show (0 : ℝ) ∈ Set.Icc 0 (1/2) by norm_num)
    (show (1/2 : ℝ) ∈ Set.Icc 0 (1/2) by norm_num)
    (show 0 ≤ (1 : ℝ) - 2*x by linarith) (show 0 ≤ 2*x by positivity)
    (show (1 - 2*x) + 2*x = 1 by ring)
  have he : ((1 - 2*x) • (0 : ℝ)) + ((2*x) • (1/2 : ℝ)) = x := by
    simp only [smul_eq_mul]
    ring
  rw [he] at hc
  have h0 : logBalance 0 = 0 := by simp [logBalance]
  have h1 : logBalance (1/2) = 0 := by
    rw [logBalance, show (1:ℝ) - 1/2 = 1/2 by norm_num, sub_self]
  simpa only [h0, h1, smul_zero, add_zero] using hc

private theorem entropyUpperHalf {p : ℝ} (hp : 0 < p) (hh : p ≤ 1/2) :
    Real.binEntropy p ≤ Real.log 2 * Real.sqrt (4*p*(1-p)) := by
  have hpos (x : ℝ) (hx : x ∈ Set.Icc p (1/2)) : 0 < variance x :=
    mul_pos (hp.trans_le hx.1) (by linarith [hx.2])
  have hmono : MonotoneOn (fun t => (Real.binEntropy t)^2 / variance t) (Set.Icc p (1/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => (Real.binEntropy t * (-logBalance t)) / (variance t)^2) (convex_Icc _ _)
    · exact (Real.binEntropy_continuous.pow 2).continuousOn.div
        (by unfold variance; fun_prop) (fun x hx => (hpos x hx).ne')
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hp.trans hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      apply HasDerivAt.hasDerivWithinAt
      convert ((Real.hasDerivAt_binEntropy hx0.ne' hx1.ne).pow 2).div
        (hasDerivAt_variance x) (hpos x ⟨hx.1.le, hx.2.le⟩).ne' using 1
      dsimp only [variance, logBalance]
      simp only [entropyFormula, Pi.pow_apply]
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := (hp.trans hx.1).le
      have hx1 : x ≤ 1 := by linarith [hx.2]
      exact div_nonneg (mul_nonneg (Real.binEntropy_nonneg hx0 hx1)
        (neg_nonneg.mpr (logBalanceSign hx0 hx.2.le))) (sq_nonneg _)
  have hc := hmono ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  change (Real.binEntropy p)^2 / variance p ≤ (Real.binEntropy (1/2))^2 / variance (1/2) at hc
  rw [entropyHalf] at hc
  have h := (div_le_iff₀ (hpos p ⟨le_rfl, hh⟩)).mp hc
  have hp1 : p ≤ 1 := by linarith
  have hrad : 0 ≤ 4*p*(1-p) := by positivity
  refine (sq_le_sq₀ (Real.binEntropy_nonneg hp.le hp1)
    (mul_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hrad]
  norm_num [variance] at h
  nlinarith

theorem target_bound : target_pred (0.6931471808) := by
  intro p hp h1
  rw [← entropyFormula]
  have h : Real.binEntropy p ≤ Real.log 2 * Real.sqrt (4*p*(1-p)) := by
    by_cases hh : p ≤ 1/2
    · exact entropyUpperHalf hp hh
    · have H := entropyUpperHalf (p := 1-p) (by linarith) (by linarith)
      rw [Real.binEntropy_one_sub, show 4*(1-p)*(1-(1-p)) = 4*p*(1-p) by ring] at H
      exact H
  exact h.trans (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Real.sqrt_nonneg _))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
