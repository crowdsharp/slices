import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fi/b42-first-prime-gap-ge14-start-113/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Prime p ≤ C Initiating a Prime Gap of Length ≥ 14 (113 → 127) (`min{p prime : forall m in [p+1 .. p+13], not Prime(m)} <= C  (293 -> sharp 113)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ (∀ m ∈ Finset.Icc (p + 1) (p + 13), ¬ Nat.Prime m) ∧ (p : ℝ) ≤ C

theorem target_bound : target_pred (113) := by
  refine ⟨113, by norm_num, ?_, le_rfl⟩
  intro m hm
  have hlo : 114 ≤ m := (Finset.mem_Icc.mp hm).1
  have hhi : m ≤ 126 := (Finset.mem_Icc.mp hm).2
  interval_cases m <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
