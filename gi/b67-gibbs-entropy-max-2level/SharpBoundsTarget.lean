module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gi/b67-gibbs-entropy-max-2level/ (exclude .lake/) -/


namespace SharpBounds

/-- 2-level entropy cap: `log(exp(-a) + exp(-b)) + min a b ≤ C * log 2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, Real.log (Real.exp (-a) + Real.exp (-b)) + min a b ≤ C * Real.log 2

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro a b
  rw [one_mul]
  have ha := Real.exp_le_exp.mpr (neg_le_neg (min_le_left a b))
  have hb := Real.exp_le_exp.mpr (neg_le_neg (min_le_right a b))
  have h : Real.exp (-a)+Real.exp (-b) ≤ 2*Real.exp (-min a b) := by linarith only [ha,hb]
  have hl := Real.log_le_log (by positivity : 0 < Real.exp (-a)+Real.exp (-b)) h
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_pos _).ne',Real.log_exp] at hl
  linarith only [hl]

end SharpBounds

#print axioms SharpBounds.target_bound
