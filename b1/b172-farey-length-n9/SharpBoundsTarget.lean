module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b172-farey-length-n9/ (exclude .lake/) -/


namespace SharpBounds

/-- Farey Sequence Length |F_9| (order N = 9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 + ∑ k ∈ Finset.Icc 1 9, Nat.totient k : ℕ) : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (29) := by
  unfold target_pred
  let count (a k : ℕ) : ℕ := Nat.rec 0 (fun j acc => acc + if a.Coprime j then 1 else 0) k
  have hcount (a k : ℕ) : count a k = ∑ j ∈ Finset.range k, if a.Coprime j then 1 else 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ]
      change count a k + (if a.Coprime k then 1 else 0) = _
      rw [ih]
  have hphi (k : ℕ) : Nat.totient k = count k k := by
    rw [Nat.totient, Finset.card_filter, hcount]
  simp only [hphi]
  have h1 : (∑ k ∈ Finset.Ico 1 9, count k k : ℕ) = 22 := by rfl
  have h9 : (∑ k ∈ Finset.Ico 9 10, count k k : ℕ) = 6 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (9 : ℕ) + 1 = 10 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 1 ≤ 9 by norm_num) (show 9 ≤ 10 by norm_num)]
  rw [h1, h9] <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
