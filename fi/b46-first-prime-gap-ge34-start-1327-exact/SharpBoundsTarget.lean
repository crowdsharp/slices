import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fi/b46-first-prime-gap-ge34-start-1327-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Prime p ≤ C Initiating a Prime Gap q − p ≥ 34 (Record Gap 1,327 → 1,361) (`min{p >= 2 prime : forall m in [p+1, p+33], not Prime(m)} <= C  (2000 -> sharp 1327)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p ∈ Finset.Icc 2 2000, Nat.Prime p ∧ (∀ m ∈ Finset.Icc (p + 1) (p + 33), ¬ Nat.Prime m) ∧ ((p : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (1327) := by
  refine ⟨1327, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by norm_num, ?_, le_rfl⟩
  intro m hm
  have hlo : 1328 ≤ m := (Finset.mem_Icc.mp hm).1
  have hhi : m ≤ 1360 := (Finset.mem_Icc.mp hm).2
  interval_cases m <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
