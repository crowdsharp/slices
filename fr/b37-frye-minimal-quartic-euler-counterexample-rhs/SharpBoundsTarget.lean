import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fr/b37-frye-minimal-quartic-euler-counterexample-rhs/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Quartic Euler Sum-of-Powers Counterexample RHS Base d ≤ C (a⁴ + b⁴ + c⁴ = d⁴) (`exists 1 <= a <= b <= c, a^4 + b^4 + c^4 = d^4 and d <= C  (Elkies 20615673 -> Frye minimal 422481)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c d : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 4 + b ^ 4 + c ^ 4 = d ^ 4 ∧ (d : ℝ) ≤ C

theorem target_bound : target_pred (422481) := by
  refine ⟨95800,217519,414560,422481,?_,?_,?_,?_,?_⟩ <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
