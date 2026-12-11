import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BinaryKlQuadraticPinskerFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BinaryKlQuadraticPinskerFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/binary-kl-quadratic-pinsker-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Binary Kullback–Leibler Divergence Quadratic Floor (D(a ‖ p) ≥ C · (a − p)²) (`binary-kl-quadratic-pinsker-floor`):
    Exact sharp quadratic lower-bound constant C = 2 on binary Kullback-Leibler divergence. -/
def BinaryKlQuadraticPinskerFloorBound (C : ℝ) : Prop :=
  ∀ (a p : ℝ), 0 < a → a < 1 → 0 < p → p < 1 →
    C * ((a - p) ^ 2) ≤ a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))

theorem target_bound : BinaryKlQuadraticPinskerFloorBound (2) := by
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

end SharpBounds

#print axioms SharpBounds.target_bound
