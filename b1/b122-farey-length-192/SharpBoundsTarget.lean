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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b122-farey-length-192/ (exclude .lake/) -/


namespace SharpBounds

/-- Farey Sequence Length |F_{192}| = 1 + Φ(192) ≥ C (Exact 11231) (Exact number of reduced fractions in [0,1] with denominator ≤ 192). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 + ∑ k ∈ Finset.Icc 1 192, Nat.totient k : ℕ) : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (11231) := by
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
  have h9 : (∑ k ∈ Finset.Ico 9 17, count k k : ℕ) = 58 := by rfl
  have h17 : (∑ k ∈ Finset.Ico 17 25, count k k : ℕ) = 100 := by rfl
  have h25 : (∑ k ∈ Finset.Ico 25 33, count k k : ℕ) = 144 := by rfl
  have h33 : (∑ k ∈ Finset.Ico 33 41, count k k : ℕ) = 166 := by rfl
  have h41 : (∑ k ∈ Finset.Ico 41 49, count k k : ℕ) = 222 := by rfl
  have h49 : (∑ k ∈ Finset.Ico 49 57, count k k : ℕ) = 252 := by rfl
  have h57 : (∑ k ∈ Finset.Ico 57 65, count k k : ℕ) = 296 := by rfl
  have h65 : (∑ k ∈ Finset.Ico 65 73, count k k : ℕ) = 328 := by rfl
  have h73 : (∑ k ∈ Finset.Ico 73 81, count k k : ℕ) = 378 := by rfl
  have h81 : (∑ k ∈ Finset.Ico 81 89, count k k : ℕ) = 402 := by rfl
  have h89 : (∑ k ∈ Finset.Ico 89 97, count k k : ℕ) = 438 := by rfl
  have h97 : (∑ k ∈ Finset.Ico 97 105, count k k : ℕ) = 520 := by rfl
  have h105 : (∑ k ∈ Finset.Ico 105 113, count k k : ℕ) = 510 := by rfl
  have h113 : (∑ k ∈ Finset.Ico 113 121, count k k : ℕ) = 550 := by rfl
  have h121 : (∑ k ∈ Finset.Ico 121 129, count k k : ℕ) = 636 := by rfl
  have h129 : (∑ k ∈ Finset.Ico 129 137, count k k : ℕ) = 612 := by rfl
  have h137 : (∑ k ∈ Finset.Ico 137 145, count k k : ℕ) = 696 := by rfl
  have h145 : (∑ k ∈ Finset.Ico 145 153, count k k : ℕ) = 750 := by rfl
  have h153 : (∑ k ∈ Finset.Ico 153 161, count k k : ℕ) = 726 := by rfl
  have h161 : (∑ k ∈ Finset.Ico 161 169, count k k : ℕ) = 804 := by rfl
  have h169 : (∑ k ∈ Finset.Ico 169 177, count k k : ℕ) = 840 := by rfl
  have h177 : (∑ k ∈ Finset.Ico 177 185, count k k : ℕ) = 890 := by rfl
  have h185 : (∑ k ∈ Finset.Ico 185 193, count k k : ℕ) = 890 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (192 : ℕ) + 1 = 193 by rfl]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 1 ≤ 9 by norm_num) (show 9 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 9 ≤ 17 by norm_num) (show 17 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 17 ≤ 25 by norm_num) (show 25 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 25 ≤ 33 by norm_num) (show 33 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 33 ≤ 41 by norm_num) (show 41 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 41 ≤ 49 by norm_num) (show 49 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 49 ≤ 57 by norm_num) (show 57 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 57 ≤ 65 by norm_num) (show 65 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 65 ≤ 73 by norm_num) (show 73 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 73 ≤ 81 by norm_num) (show 81 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 81 ≤ 89 by norm_num) (show 89 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 89 ≤ 97 by norm_num) (show 97 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 97 ≤ 105 by norm_num) (show 105 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 105 ≤ 113 by norm_num) (show 113 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 113 ≤ 121 by norm_num) (show 121 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 121 ≤ 129 by norm_num) (show 129 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 129 ≤ 137 by norm_num) (show 137 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 137 ≤ 145 by norm_num) (show 145 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 145 ≤ 153 by norm_num) (show 153 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 153 ≤ 161 by norm_num) (show 161 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 161 ≤ 169 by norm_num) (show 169 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 169 ≤ 177 by norm_num) (show 177 ≤ 193 by norm_num)]
  rw [← Finset.sum_Ico_consecutive (fun k => count k k) (show 177 ≤ 185 by norm_num) (show 185 ≤ 193 by norm_num)]
  norm_num [h1, h9, h17, h25, h33, h41, h49, h57, h65, h73, h81, h89, h97, h105, h113, h121, h129, h137, h145, h153, h161, h169, h177, h185]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
