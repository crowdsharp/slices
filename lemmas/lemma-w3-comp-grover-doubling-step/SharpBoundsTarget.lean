import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comp_grover_doubling_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comp_grover_doubling_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comp-grover-doubling-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comp-grover-doubling-step/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Adding 2 Qubits Exactly Doubles Grover Queries. -/
noncomputable def lemma_w3_comp_grover_doubling_step_spec : Prop :=
  ∀ k : ℕ, (Real.pi / 4) * Real.sqrt ((2 ^ (k + 2) : ℕ) : ℝ) = 2 * ((Real.pi / 4) * Real.sqrt ((2 ^ k : ℕ) : ℝ))

theorem target_lemma : lemma_w3_comp_grover_doubling_step_spec := by
  intro k
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add, mul_comm ((2 : ℝ)^k), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)^2),
    Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
