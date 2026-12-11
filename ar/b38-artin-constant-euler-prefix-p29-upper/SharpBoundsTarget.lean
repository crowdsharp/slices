module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ar/b38-artin-constant-euler-prefix-p29-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Truncated Artin Constant Upper Bound ∏_{2≤p≤29} (1 − 1/(p(p−1))) ≤ C (`prod_{2 <= p <= 29 prime} (1 - 1 / (p * (p - 1))) <= C  (0.37672305... vs C_Artin = 0.3739558...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 2 29).filter Nat.Prime).prod (fun p => (1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (476667196558145 / 1265298744213504) := by
  unfold target_pred
  rw [show (Finset.Icc 2 29).filter Nat.Prime = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) by
    ext k
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hL,hU⟩,hp⟩
      interval_cases k <;> norm_num at hp <;> norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num]
  norm_num [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
