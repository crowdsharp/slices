import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b68_clarkson_p4_expand_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b68_clarkson_p4_expand_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b68-clarkson-p4-expand`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b68-clarkson-p4-expand/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Clarkson L⁴ Expansion Identity: ((a+b)/2)⁴ + ((a-b)/2)⁴ = (a⁴ + 6a²b² + b⁴)/8 -/
noncomputable def lem_b68_clarkson_p4_expand_spec : Prop :=
  ∀ a b : ℝ, ((a + b) / 2) ^ 4 + ((a - b) / 2) ^ 4 = (a ^ 4 + 6 * a ^ 2 * b ^ 2 + b ^ 4) / 8

theorem target_lemma : lem_b68_clarkson_p4_expand_spec := by
  unfold lem_b68_clarkson_p4_expand_spec
  intros
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
