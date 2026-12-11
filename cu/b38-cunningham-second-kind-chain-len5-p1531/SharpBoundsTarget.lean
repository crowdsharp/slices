import Mathlib.Data.Finset.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b38-cunningham-second-kind-chain-len5-p1531/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Second-Kind Cunningham Chain Length L ≥ C Starting at p₀ ≤ 2000 (p_{i+1} = 2p_i − 1) (`max_{p_0 <= 2000} max{L >= 1 : forall j < L, 2^j * (p_0 - 1) + 1 prime} >= C  (sharp max = 5 at p_0 = 1531)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p0 L : ℕ, 2 ≤ p0 ∧ p0 ≤ 2000 ∧ 1 ≤ L ∧ (∀ j ∈ Finset.range L, Nat.Prime (2 ^ j * (p0 - 1) + 1)) ∧ C ≤ (L : ℝ)

theorem target_bound : target_pred (5) := by
  refine ⟨1531, 5, by decide, by decide, by decide, ?_, by norm_num⟩
  intro j hj
  have hj5 := Finset.mem_range.mp hj
  interval_cases j <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
