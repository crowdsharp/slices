import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b68_hm_am_factor_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b68_hm_am_factor_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b68-hm-am-factor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b68-hm-am-factor/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- HM–AM Algebraic Core: (a + b)(1/a + 1/b) - 4 = (a - b)² / (a b) -/
noncomputable def lem_b68_hm_am_factor_spec : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → 4 ≤ (a + b) * (1 / a + 1 / b)

theorem target_lemma : lem_b68_hm_am_factor_spec := by
  intro a b ha hb
  have h : (a+b)*(1/a+1/b)-4 = (a-b)^2/(a*b) := by
    field_simp [ha.ne',hb.ne']
    ring
  have h' := div_nonneg (sq_nonneg (a-b)) (mul_nonneg ha.le hb.le)
  rw [← h] at h'
  linarith only [h']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
