import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b71_euler_pi_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b71_euler_pi_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b71-euler-pi-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b71-euler-pi-identity/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Euler's Identity: Complex.exp (I * π) + 1 = 0 -/
noncomputable def lem_b71_euler_pi_identity_spec : Prop :=
  Complex.exp (Complex.I * Real.pi) + 1 = 0 ∧ ∀ k : ℤ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1

theorem target_lemma : lem_b71_euler_pi_identity_spec := by
  constructor
  · rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
    exact neg_add_cancel 1
  · intro k
    rw [mul_comm _ (k : ℂ)]
    exact Complex.exp_int_mul_two_pi_mul_I k

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
