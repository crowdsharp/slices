import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under es/b37-estermann-n2-plus-1-euler-prefix-p29-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Estermann Squarefree n² + 1 Euler Prefix ∏_{p≤29, p≡1 mod 4} (1 − 2/p²) ≤ C (`prod_{p <= 29 prime, p % 4 = 1} (1 - 2 / p^2) <= C  (924885913 / 1026882025 = 0.900674...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 5 29).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).prod (fun p => (1 : ℝ) - 2 / ((p : ℝ) ^ 2))) ≤ C

theorem target_bound : target_pred (924885913/1026882025) := by
  have hp : ((Finset.Icc 5 29).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1)) =
      ({5, 13, 17, 29} : Finset ℕ) := by decide +kernel
  unfold target_pred
  rw [hp]
  norm_num [Finset.prod_insert]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
