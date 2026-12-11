import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b65_valiant_vazirani_quad_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b65_valiant_vazirani_quad_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b65-valiant-vazirani-quad`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b65-valiant-vazirani-quad/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Valiant–Vazirani Isolation Quadratic Floor: μ ∈ [1/4, 1/2] → μ(1 - μ) ≥ 3/16 -/
noncomputable def lem_b65_valiant_vazirani_quad_spec : Prop :=
  ∀ μ : ℝ, (1 : ℝ)/4 ≤ μ → μ ≤ (1 : ℝ)/2 → (3 : ℝ)/16 ≤ μ * (1 - μ)

theorem target_lemma : lem_b65_valiant_vazirani_quad_spec := by
  intro μ hlo hhi
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 3/4 - μ by linarith)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
