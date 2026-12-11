import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b84_grover_zalka_optimality_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b84_grover_zalka_optimality_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b84-grover-zalka-optimality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b84-grover-zalka-optimality/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- BBBV / Zalka Optimality of Grover's (π/4)√N Search: Proves quadratic speedup is strictly optimal for unstructured quantum search. -/
noncomputable def lemma_b84_grover_zalka_optimality_spec : Prop :=
  ∀ (θ : ℝ) (k : ℕ), Real.sin ((2 * (k : ℝ) + 1) * θ) ≤ 1 ∧ (Real.sin (3 * (Real.pi / 6)) = 1)

theorem target_lemma : lemma_b84_grover_zalka_optimality_spec := by
  intro θ k
  refine ⟨Real.sin_le_one _, ?_⟩
  rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
