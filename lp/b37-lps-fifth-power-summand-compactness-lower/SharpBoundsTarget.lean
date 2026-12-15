import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lp/b37-lps-fifth-power-summand-compactness-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Fifth-Power Euler Counterexample Top-Summand Ratio a₄ / d ≥ C (a₁⁵ + a₂⁵ + a₃⁵ + a₄⁵ = d⁵) (`exists 1 <= a_1 <= a_2 <= a_3 <= a_4, a_1^5 + a_2^5 + a_3^5 + a_4^5 = d^5 and a_4 / d >= C  (133 / 144 = 0.923611...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a1 a2 a3 a4 d : ℕ, 1 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧ a3 ≤ a4 ∧ a1 ^ 5 + a2 ^ 5 + a3 ^ 5 + a4 ^ 5 = d ^ 5 ∧ C * (d : ℝ) ≤ (a4 : ℝ)

theorem target_bound : target_pred (133/144) := by
  refine ⟨27,84,110,133,144,?_,?_,?_,?_,?_,?_⟩ <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
