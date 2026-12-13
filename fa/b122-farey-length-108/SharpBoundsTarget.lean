module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b122-farey-length-108/ (exclude .lake/) -/


namespace SharpBounds

/-- Farey Sequence Length |F_{108}| = 1 + Φ(108) ≥ C (Exact 3569) (Exact number of reduced fractions in [0,1] with denominator ≤ 108). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 + ∑ k ∈ Finset.Icc 1 108, Nat.totient k : ℕ) : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (3569) := by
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
  let total : ℕ → ℕ := Nat.rec 0 (fun k acc => acc + count (k + 1) (k + 1))
  have htotal (k : ℕ) : (∑ j ∈ Finset.Icc 1 k, count j j) = total k := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ih]
  have hvalue : total 108 = 3568 := rfl
  rw [htotal, hvalue]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
