import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_ravi_substitution_euler_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_ravi_substitution_euler_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ravi-substitution-euler`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ravi-substitution-euler/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Ravi Substitution (a=y+z, b=z+x, c=x+y) ⇒ Euler R ≥ 2r -/
noncomputable def lemma_ravi_substitution_euler_spec : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 8 * x * y * z ≤ (x + y) * (y + z) * (z + x)

theorem target_lemma : lemma_ravi_substitution_euler_spec := by
  intro x y z hx hy hz
  nlinarith only [mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (z-x)),
    mul_nonneg hz (sq_nonneg (x-y))]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
