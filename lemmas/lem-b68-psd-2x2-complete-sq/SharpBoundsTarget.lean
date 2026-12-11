import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b68_psd_2x2_complete_sq_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b68_psd_2x2_complete_sq_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b68-psd-2x2-complete-sq`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b68-psd-2x2-complete-sq/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 2×2 PSD Quadratic Completion: a(ax² + 2bxy + dy²) = (ax + by)² + (ad - b²)y² -/
noncomputable def lem_b68_psd_2x2_complete_sq_spec : Prop :=
  ∀ a b d x y : ℝ, a * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) = (a * x + b * y) ^ 2 + (a * d - b ^ 2) * y ^ 2

theorem target_lemma : lem_b68_psd_2x2_complete_sq_spec := by
  unfold lem_b68_psd_2x2_complete_sq_spec
  intros
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
