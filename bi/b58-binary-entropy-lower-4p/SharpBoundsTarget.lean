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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b58-binary-entropy-lower-4p/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Binary Entropy Quadratic Lower Bound:
    for `p ∈ (0, 1)`, `C · 4 p (1 - p) ≤ -p log p - (1 - p) log(1 - p)` (exact `C = log 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    C * (4 * p * (1 - p)) ≤ -(p * Real.log p + (1 - p) * Real.log (1 - p))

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
  x^2 * Real.log x - (1 - x)^2 * Real.log (1 - x)

private def logBalanceSlope (x : ℝ) : ℝ :=
  (2 * (x * Real.log x) + x) + (2 * ((1 - x) * Real.log (1 - x)) + (1 - x))

private theorem hasDerivAt_sq_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t^2 * Real.log t) (2*(x * Real.log x) + x) x := by
  convert (hasDerivAt_id x).mul (Real.hasDerivAt_mul_log hx) using 1
  · funext t
    simp only [Pi.mul_apply, id_eq]
    ring
  · simp only [id_eq]
    ring

private theorem hasDerivAt_logBalance {x : ℝ} (hx : x ≠ 0) (hy : 1 - x ≠ 0) :
    HasDerivAt logBalance (logBalanceSlope x) x := by
  convert (hasDerivAt_sq_mul_log hx).sub
    ((hasDerivAt_sq_mul_log hy).comp x (hasDerivAt_complement x)) using 1
  · rfl
  · simp only [logBalanceSlope]
    ring

private theorem hasDerivAt_logBalanceSlope {x : ℝ} (hx : x ≠ 0) (hy : 1 - x ≠ 0) :
    HasDerivAt logBalanceSlope (2*Real.log x - 2*Real.log (1-x)) x := by
  have hd (a : ℝ) (ha : a ≠ 0) :
      HasDerivAt (fun t => 2*(t*Real.log t)+t) (2*(Real.log a+1)+1) a :=
    ((Real.hasDerivAt_mul_log ha).const_mul 2).add (hasDerivAt_id a)
  convert (hd x hx).add ((hd _ hy).comp x (hasDerivAt_complement x)) using 1
  · rfl
  · ring

private theorem logBalanceSign {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    0 ≤ logBalance x := by
  have hcont : Continuous (fun t : ℝ => t^2 * Real.log t) := by
    convert continuous_id.mul Real.continuous_mul_log using 1
    funext t
    simp only [Pi.mul_apply, id_eq]
    ring
  have h : ConcaveOn ℝ (Set.Icc 0 (1/2)) logBalance := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := logBalanceSlope)
      (f'' := fun t => 2*Real.log t - 2*Real.log (1-t)) (convex_Icc _ _)
    · exact (hcont.sub (hcont.comp (continuous_const.sub continuous_id))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_logBalance ht.1.ne' (by linarith [ht.2])).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_logBalanceSlope ht.1.ne' (by linarith [ht.2])).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlog := Real.log_le_log ht.1 (show t ≤ 1-t by linarith [ht.2])
      linarith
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

private theorem entropyLowerHalf {p : ℝ} (hp : 0 < p) (hh : p ≤ 1/2) :
    Real.log 2 * (4*p*(1-p)) ≤ Real.binEntropy p := by
  have hpos (x : ℝ) (hx : x ∈ Set.Icc p (1/2)) : 0 < variance x :=
    mul_pos (hp.trans_le hx.1) (by linarith [hx.2])
  have hanti : AntitoneOn (fun t => Real.binEntropy t / variance t) (Set.Icc p (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -logBalance t / (variance t)^2)
      (convex_Icc _ _)
    · exact Real.binEntropy_continuous.continuousOn.div (by unfold variance; fun_prop)
        (fun x hx => (hpos x hx).ne')
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hp.trans hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      apply HasDerivAt.hasDerivWithinAt
      convert (Real.hasDerivAt_binEntropy hx0.ne' hx1.ne).div (hasDerivAt_variance x)
        (hpos x ⟨hx.1.le, hx.2.le⟩).ne' using 1
      rw [entropyFormula]
      dsimp only [variance, logBalance]
      ring
    · intro x hx
      rw [interior_Icc] at hx
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (logBalanceSign (hp.trans hx.1).le hx.2.le)) (sq_nonneg _)
  have hc := hanti ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  change Real.binEntropy (1/2) / variance (1/2) ≤ Real.binEntropy p / variance p at hc
  rw [entropyHalf] at hc
  have h := (le_div_iff₀ (hpos p ⟨le_rfl, hh⟩)).mp hc
  norm_num [variance] at h
  linarith

theorem target_bound : target_pred (0.6931471803) := by
  intro p hp h1
  rw [← entropyFormula]
  have h : Real.log 2 * (4*p*(1-p)) ≤ Real.binEntropy p := by
    by_cases hh : p ≤ 1/2
    · exact entropyLowerHalf hp hh
    · have H := entropyLowerHalf (p := 1-p) (by linarith) (by linarith)
      rw [Real.binEntropy_one_sub, show 4*(1-p)*(1-(1-p)) = 4*p*(1-p) by ring] at H
      exact H
  exact (mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (by positivity)).trans h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
