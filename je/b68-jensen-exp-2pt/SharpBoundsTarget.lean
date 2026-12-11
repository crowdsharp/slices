import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Exp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under je/b68-jensen-exp-2pt/ (exclude .lake/) -/


namespace SharpBounds

/-- Jensen's inequality for `Real.exp`: `exp((a + b) / 2) ≤ C * ((exp a + exp b) / 2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, Real.exp ((a + b) / 2) ≤ C * ((Real.exp a + Real.exp b) / 2)

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one,?_⟩
  intro a b
  rw [one_mul]
  have fav : Real.exp ((a+b)/2)^2 = Real.exp a * Real.exp b := by
    rw [pow_two,← Real.exp_add,show (a+b)/2+(a+b)/2=a+b by ring,Real.exp_add]
  have hp := Real.exp_pos a
  have hq := Real.exp_pos b
  apply (sq_le_sq₀ (Real.exp_nonneg _) (by linarith only [hp,hq])).1
  rw [fav]
  nlinarith only [sq_nonneg (Real.exp a-Real.exp b)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
