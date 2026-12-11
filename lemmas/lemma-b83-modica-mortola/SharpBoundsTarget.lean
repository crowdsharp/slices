import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b83_modica_mortola_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b83_modica_mortola_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b83-modica-mortola`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b83-modica-mortola/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Modica–Mortola Phase-Field Γ-Convergence Theorem: Connects diffuse Allen–Cahn interfaces to sharp minimal-perimeter surfaces. -/
noncomputable def lemma_b83_modica_mortola_spec : Prop :=
  ∀ (ε g w : ℝ), 0 < ε → 0 ≤ g → 0 ≤ w → 2 * g * w ≤ (ε / 2) * g ^ 2 + (2 / ε) * w ^ 2

theorem target_lemma : lemma_b83_modica_mortola_spec := by
  intro eps g sw heps _ _
  have h : ((eps/2)*g^2+(2/eps)*sw^2) - (2*g*sw) = (eps*g - 2*sw)^2/(2*eps) := by
    field_simp [heps.ne']
    <;> ring
  apply sub_nonneg.mp
  rw [h]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) heps.le)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
