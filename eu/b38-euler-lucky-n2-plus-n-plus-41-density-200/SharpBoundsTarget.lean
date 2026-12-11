module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/b38-euler-lucky-n2-plus-n-plus-41-density-200/ (exclude .lake/) -/


namespace SharpBounds

/-- Prime Hit Density #{0 ≤ n ≤ 199 : n² + n + 41 Prime} / 200 ≥ C on Euler's Quadratic (`|{0 <= n <= 199 : n^2 + n + 41 is prime}| / 200 >= C  (156 / 200 = 0.78)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 200 ≤ ((((Finset.range 200).filter (fun n => Nat.Prime (n ^ 2 + n + 41))).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (7 / 10) := by
  unfold target_pred
  let S : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 83, 85, 86, 88, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 124, 125, 128, 129, 131, 132, 133, 134, 135, 137, 139, 141, 142, 144, 145, 146, 148, 149, 150, 151, 152, 153, 154, 156, 157, 158, 160, 165, 166, 167, 168, 169, 171, 174, 175, 176, 177, 179, 180, 181, 182, 183, 188, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199}
  have incl : S ⊆ (Finset.range 200).filter (fun n : ℕ => Nat.Prime (n^2+n+41)) := by
    intro n hn
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc,Finset.mem_range], by norm_num⟩
  have hc : S.card = 156 := by decide
  have h := Finset.card_le_card incl
  rw [hc] at h
  have hr : (156:ℝ) ≤ ((Finset.range 200).filter (fun n : ℕ => Nat.Prime (n^2+n+41))).card := by exact_mod_cast h
  linarith only [hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
