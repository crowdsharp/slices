/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-chernoff-kl-multiplicative-tail`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-chernoff-kl-multiplicative-tail/ (exclude .lake/) -/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Chernoff–Sanov Binary KL-Divergence Tail & Quadratic Hoeffding Exponent Theorem (`summit-chernoff-kl-multiplicative-tail`):
    For any p ∈ (0, 1) and threshold a ∈ [p, 1), the Cramér–Chernoff Legendre transform inf_{t ≥ 0} e^{−t a}(1 − p + p e^t) equals exp(−D(a ‖ p)) ≤ exp(−2(a − p)²).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-chernoff-kl-multiplicative-tail/`. -/
def target_conjecture : Prop :=
  ∀ (p a : ℝ),
    0 < p → p ≤ a → a < 1 →
    ∃ t : ℝ, 0 ≤ t ∧
      Real.exp (-t * a) * (1 - p + p * Real.exp t) =
        Real.exp (-(a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p)))) ∧
      2 * ((a - p) ^ 2) ≤ a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))

private theorem bernoulliTilt (p a : ℝ) (hp : 0 < p) (hpa : p ≤ a) (ha : a < 1) :
    let t := Real.log ((a * (1 - p)) / (p * (1 - a)))
    0 ≤ t ∧
    Real.exp (-t * a) * (1 - p + p * Real.exp t) =
      Real.exp (-(a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p)))) := by
  let R := a * (1 - p) / (p * (1 - a))
  let Q := (1 - a) / (1 - p)
  have ha0 := hp.trans_le hpa
  have ha1 : 0 < 1 - a := sub_pos.mpr ha
  have hp1 : 0 < 1 - p := sub_pos.mpr (hpa.trans_lt ha)
  have hR : 0 < R := div_pos (mul_pos ha0 hp1) (mul_pos hp ha1)
  have hQ : 0 < Q := div_pos ha1 hp1
  have hR1 : 1 ≤ R := by
    apply (le_div_iff₀ (mul_pos hp ha1)).mpr
    linarith only [hpa]
  change 0 ≤ Real.log R ∧ _
  refine ⟨Real.log_nonneg hR1, ?_⟩
  have hfactor : 1 - p + p * R = 1 / Q := by
    dsimp only [R, Q]
    field_simp [hp.ne', ha1.ne', hp1.ne'] <;> ring
  have hratio : R = (a / p) / Q := by
    dsimp only [R, Q]
    field_simp [hp.ne', ha1.ne', hp1.ne'] <;> ring
  have hlogR : Real.log R = Real.log (a / p) - Real.log Q := by
    rw [hratio, Real.log_div (div_pos ha0 hp).ne' hQ.ne']
  have hinv : Real.log (1 / Q) = -Real.log Q := by
    rw [Real.log_div one_ne_zero hQ.ne', Real.log_one, zero_sub]
  change Real.exp (-Real.log R * a) * (1 - p + p * Real.exp (Real.log R)) = _
  rw [Real.exp_log hR, hfactor, ← Real.exp_log (one_div_pos.mpr hQ), ← Real.exp_add, hinv, hlogR]
  congr 1
  change -(Real.log (a / p) - Real.log Q) * a - Real.log Q =
    -(a * Real.log (a / p) + (1 - a) * Real.log Q)
  ring

private def BinaryKlQuadraticPinskerFloorBound (C : ℝ) : Prop :=
  ∀ (a p : ℝ), 0 < a → a < 1 → 0 < p → p < 1 →
    C * ((a - p) ^ 2) ≤ a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))

private theorem binary_kl_floor : BinaryKlQuadraticPinskerFloorBound (2) := by
  intro a p ha ha1 hp hp1
  let f (q : ℝ) := a * (Real.log a - Real.log q) +
    (1 - a) * (Real.log (1 - a) - Real.log (1 - q)) - 2 * (a - q) ^ 2
  have hderiv (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
      HasDerivAt f ((q - a) * (1 - 4 * q * (1 - q)) / (q * (1 - q))) q := by
    have hq := sub_pos.mpr hq1
    have hlog := Real.hasDerivAt_log hq0.ne'
    have hshift : HasDerivAt (fun t : ℝ => 1 - t) (-1) q := by
      convert ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)) using 1
      · rfl
      · norm_num
    have hshiftA : HasDerivAt (fun t : ℝ => a - t) (-1) q := by
      convert ((hasDerivAt_const q a).sub (hasDerivAt_id q)) using 1
      · rfl
      · norm_num
    have hlogShift := (Real.hasDerivAt_log hq.ne').comp q hshift
    have hd₁ := ((hasDerivAt_const q (Real.log a)).sub hlog).const_mul a
    have hd₂ := ((hasDerivAt_const q (Real.log (1 - a))).sub hlogShift).const_mul (1 - a)
    have hd₃ := (hshiftA.pow 2).const_mul (2 : ℝ)
    convert (hd₁.add hd₂).sub hd₃ using 1
    · rfl
    · simp only [zero_sub, mul_neg, mul_one, Nat.reduceSub, pow_one]
      field_simp [hq0.ne', hq.ne']
      ring
  have hcoef (q : ℝ) : 0 ≤ 1 - 4 * q * (1 - q) := by
    nlinarith only [sq_nonneg (2 * q - 1)]
  have hmono {l r : ℝ} (hl : 0 < l) (hr : r < 1) (hla : a ≤ l) :
      MonotoneOn f (Set.Icc l r) := by
    have H (q : ℝ) (hq : q ∈ Set.Icc l r) := hderiv q (hl.trans_le hq.1) (hq.2.trans_lt hr)
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
    · exact fun q hq => (H q hq).continuousAt.continuousWithinAt
    · exact fun q hq => (H q (interior_subset hq)).differentiableAt.differentiableWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc l r := interior_subset hq
      rw [(H q hq').deriv]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hla.trans hq'.1)) (hcoef q))
        (mul_nonneg (hl.trans_le hq'.1).le (sub_nonneg.mpr (hq'.2.trans hr.le)))
  have hanti {l r : ℝ} (hl : 0 < l) (hr : r < 1) (hra : r ≤ a) :
      AntitoneOn f (Set.Icc l r) := by
    have H (q : ℝ) (hq : q ∈ Set.Icc l r) := hderiv q (hl.trans_le hq.1) (hq.2.trans_lt hr)
    apply antitoneOn_of_deriv_nonpos (convex_Icc l r)
    · exact fun q hq => (H q hq).continuousAt.continuousWithinAt
    · exact fun q hq => (H q (interior_subset hq)).differentiableAt.differentiableWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc l r := interior_subset hq
      rw [(H q hq').deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq'.2.trans hra)) (hcoef q))
        (mul_nonneg (hl.trans_le hq'.1).le (sub_nonneg.mpr (hq'.2.trans hr.le)))
  have hmin : f a ≤ f p := by
    rcases le_total a p with hap | hpa
    · exact hmono ha hp1 le_rfl ⟨le_rfl, hap⟩ ⟨hap, le_rfl⟩ hap
    · exact hanti hp ha1 le_rfl ⟨le_rfl, hpa⟩ ⟨hpa, le_rfl⟩ hpa
  have hzero : f a = 0 := by simp [f]
  rw [hzero] at hmin
  rw [Real.log_div ha.ne' hp.ne', Real.log_div (sub_pos.mpr ha1).ne' (sub_pos.mpr hp1).ne']
  exact sub_nonneg.mp hmin

theorem target_theorem : target_conjecture := by
  intro p a hp hpa ha
  obtain ⟨ht, htilt⟩ := bernoulliTilt p a hp hpa ha
  exact ⟨Real.log (a * (1-p) / (p * (1-a))), ht, htilt,
    binary_kl_floor a p (hp.trans_le hpa) ha hp (hpa.trans_lt ha)⟩

#print axioms target_theorem

end SharpBounds
