import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-chernoff-deviation-vs-kl-rate/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Bernoulli(1/4) Empirical Threshold a vs. Exact Cramér–Chernoff KL Exponent D(a ‖ 1/4) (`pareto-chernoff-deviation-vs-kl-rate`):
    2D empirical deviation threshold a vs. exact binary KL large-deviation exponent D(a || 1/4). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 / 4 : ℝ) < x ∧ x < 1 ∧ 0 < y ∧
  ∃ a : ℝ, (1 / 4 : ℝ) < a ∧ a ≤ x ∧
    ∀ p : ℝ, p = (1 / 4 : ℝ) →
      ∃ t : ℝ, 0 ≤ t ∧
        Real.exp (-t * a) * (1 - p + p * Real.exp t) ≤ Real.exp (-y)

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

theorem target_point : pareto_pred (1/2) (899/6250) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro p hp
  subst p
  let t := Real.log (((1 / 2 : ℝ) * (1 - 1 / 4)) / ((1 / 4) * (1 - 1 / 2)))
  have ht := bernoulliTilt (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨t, ht.1, ?_⟩
  change Real.exp (-t * (1 / 2)) * (1 - 1 / 4 + 1 / 4 * Real.exp t) ≤ Real.exp (-(899 / 6250))
  rw [ht.2]
  apply Real.exp_le_exp.mpr
  have hlog := Real.sum_range_le_log_div (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hlog
  have hmul := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (2 / 3 : ℝ) ≠ 0 by norm_num)
  norm_num at hmul ⊢
  linarith only [hlog, hmul]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
