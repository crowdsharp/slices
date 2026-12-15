import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under no/b46-norrie-fourth-powers-4terms-353-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Norrie's Minimal 4-Term Fourth-Power Sum RHS d ≤ C Solving a⁴ + b⁴ + c⁴ + e⁴ = d⁴ (353⁴ = 30⁴+120⁴+272⁴+315⁴) (`min{d >= 1 : exists 1 <= a <= b <= c <= e < d, a^4 + b^4 + c^4 + e^4 = d^4} <= C  (651 -> sharp 353)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ d ∈ Finset.Icc 1 400, ∃ a ∈ Finset.Icc 1 d, ∃ b ∈ Finset.Icc a d, ∃ c ∈ Finset.Icc b d, ∃ e ∈ Finset.Icc c d, a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4 = d ^ 4 ∧ ((d : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (353) := by
  refine ⟨353,?_,30,?_,120,?_,272,?_,315,?_,?_,?_⟩ <;>
    norm_num [Finset.mem_Icc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
