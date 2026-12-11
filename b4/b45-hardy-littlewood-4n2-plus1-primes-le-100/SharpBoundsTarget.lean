module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b45-hardy-littlewood-4n2-plus1-primes-le-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Hardy–Littlewood Even-Square Polynomial Prime Count #{1 ≤ n ≤ 100 : 4n² + 1 Prime} ≥ C (Exact 33) (`|{1 <= n <= 100 : 4*n^2 + 1 prime}| >= C  (26 -> sharp 33)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 100).filter (fun n => Nat.Prime (4 * n ^ 2 + 1))).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (33) := by
  unfold target_pred
  let S : Finset ℕ := {1, 2, 3, 5, 7, 8, 10, 12, 13, 18, 20, 27, 28, 33, 37, 42, 45, 47, 55, 58, 60, 62, 63, 65, 67, 73, 75, 78, 80, 85, 88, 90, 92}
  have incl : S ⊆ (Finset.Icc 1 100).filter (fun n : ℕ => Nat.Prime (4*n^2+1)) := by
    intro n hn
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc,Finset.mem_range], by norm_num⟩
  have hc : S.card = 33 := by decide
  have h := Finset.card_le_card incl
  rw [hc] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
