import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b67_kramers_wannier_sinh_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b67_kramers_wannier_sinh_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b67-kramers-wannier-sinh`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b67-kramers-wannier-sinh/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Kramers–Wannier Identity: sinh(log(1 + √2)) = 1 -/
noncomputable def lem_b67_kramers_wannier_sinh_spec : Prop :=
  ∃ (βc : ℝ), βc = Real.log (1 + Real.sqrt 2) ∧ Real.sinh βc = 1 ∧ ∀ x : ℝ, 0 ≤ x → x < βc → Real.sinh x < 1

theorem target_lemma : lem_b67_kramers_wannier_sinh_spec := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hd : 0 < 1 + Real.sqrt 2 := by linarith only [hs]
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : Real.sinh (Real.log (1 + Real.sqrt 2)) = 1 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hd]
    field_simp [hd.ne']
    nlinarith only [hs2]
  exact ⟨_,rfl,hr,fun x _ hx => (Real.sinh_strictMono hx).trans_eq hr⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
