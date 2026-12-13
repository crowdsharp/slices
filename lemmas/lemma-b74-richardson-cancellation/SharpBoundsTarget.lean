import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b74_richardson_cancellation_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b74_richardson_cancellation_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b74-richardson-cancellation`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b74-richardson-cancellation/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Richardson–Romberg Leading-Order Cancellation: Boosts quadrature order by 2 per extrapolation column. -/
noncomputable def lemma_b74_richardson_cancellation_spec : Prop :=
  ∀ (I c₂ c₄ h : ℝ), let T := fun step : ℝ => I + c₂ * step ^ 2 + c₄ * step ^ 4; (4 * T (h / 2) - T h) / 3 - I = -(1 / 4 : ℝ) * c₄ * h ^ 4

theorem target_lemma : lemma_b74_richardson_cancellation_spec := by
  intro I c2 c4 h
  dsimp only
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
