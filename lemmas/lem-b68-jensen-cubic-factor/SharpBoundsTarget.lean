import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b68_jensen_cubic_factor_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b68_jensen_cubic_factor_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b68-jensen-cubic-factor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b68-jensen-cubic-factor/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Cubic Midpoint Convexity Factorization: (a³+b³)/2 - ((a+b)/2)³ = 3(a+b)(a-b)²/8 -/
noncomputable def lem_b68_jensen_cubic_factor_spec : Prop :=
  ∀ a b : ℝ, (a ^ 3 + b ^ 3) / 2 - ((a + b) / 2) ^ 3 = (3 : ℝ) / 8 * (a + b) * (a - b) ^ 2

theorem target_lemma : lem_b68_jensen_cubic_factor_spec := by
  unfold lem_b68_jensen_cubic_factor_spec
  intros
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
